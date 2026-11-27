'use strict';

// Exercise the real rendering functions without a browser or runtime packages.
// This small DOM double records only the elements/text/attributes they create.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const dist = path.resolve(__dirname, '../dist');
const script = fs.readFileSync(path.join(dist, 'app.js'), 'utf8');
const paper = JSON.parse(fs.readFileSync(path.join(dist, 'paper.json'), 'utf8'));
const proof = JSON.parse(fs.readFileSync(path.join(dist, 'proof-data.json'), 'utf8'));
const approvedSource = fs.readFileSync(path.resolve(__dirname, '../scripts/manuscript-baseline.tex'), 'utf8');
const activeSource = approvedSource.replace(/(^|[^\\])((?:\\\\)*)%[^\r\n]*/gm, '$1$2');
const sourceBody = activeSource.split('\\begin{document}')[1]?.split('\\end{document}')[0];
assert.ok(sourceBody, 'The approved revised baseline has a complete document');
const sourceStatementCount = [...sourceBody.matchAll(/\\begin\s*\{(?:theorem|proposition|lemma|definition|corollary|remark)\}/g)].length;
const sourceFigureCount = [...sourceBody.matchAll(/\\begin\s*\{figure\*?\}/g)].length;
assert.equal(paper.statements.length, sourceStatementCount, 'Every approved numbered statement is present');
assert.equal(paper.sections.length, [...sourceBody.matchAll(/\\section\*?\s*\{/g)].length, 'Every approved section is present');
const appendixBody = sourceBody.split('\\appendix')[1] || '';
const sourceAppendixCount = [...appendixBody.matchAll(/\\section\*?\s*\{/g)].length;
assert.deepEqual(paper.sections.filter((section) => section.appendix).map((section) => section.number),
  Array.from({ length: sourceAppendixCount }, (_, index) => String.fromCharCode(65 + index)),
  'Appendix numbering follows the current author source');
const manuscript = (paper.preAbstractHtml || '') + (paper.abstractHtml || '') + (paper.frontMatterHtml || '') + paper.sections.map((section) => section.html).join('\n');
const htmlIds = [...manuscript.matchAll(/\sid="([^"]+)"/g)].map((match) => match[1]);
const modulesByPath = new Map(proof.modules.map((module) => [module.path, module]));
for (const statement of paper.statements) {
  assert.equal(htmlIds.filter((id) => id === statement.id).length, 1, `${statement.id}: one actual manuscript anchor`);
  assert.ok(manuscript.includes(`data-statement-id="${statement.id}"`), `${statement.id}: actual manuscript statement hook`);
}
assert.equal(paper.figures.length, sourceFigureCount, 'Every approved figure has generated metadata');
assert.equal([...manuscript.matchAll(/<figure\b/g)].length, sourceFigureCount, 'Every approved figure is displayed');
assert.equal([...manuscript.matchAll(/<figcaption\b/g)].length, sourceFigureCount, 'Every displayed figure has one caption');
assert.equal([...manuscript.matchAll(/<picture\b/g)].length, sourceFigureCount, 'Every figure uses a responsive picture');
assert.ok(!manuscript.includes('paper-figure-missing'), 'The displayed paper has no missing image placeholders');
for (const [index, figure] of paper.figures.entries()) {
  assert.equal(figure.number, String(index + 1), `${figure.id}: global figure counter`);
  assert.equal(htmlIds.filter((id) => id === figure.id).length, 1, `${figure.id}: one actual figure anchor`);
  assert.ok(figure.asset.alt.trim(), `${figure.id}: meaningful alternative text is supplied`);
  assert.match(figure.asset.src, /^figures\/[A-Za-z0-9_./-]+\.svg$/, `${figure.id}: registered relative SVG`);
  assert.ok(!figure.asset.src.split('/').includes('..'), `${figure.id}: no asset traversal`);
  const assetPath = fs.realpathSync(path.resolve(dist, figure.asset.src));
  assert.ok(assetPath.startsWith(fs.realpathSync(path.join(dist, 'figures')) + path.sep), `${figure.id}: resolved asset stays in figures`);
  assert.ok(fs.statSync(assetPath).isFile(), `${figure.id}: deployed image exists`);
  assert.ok(Number.isInteger(figure.source.line) && figure.source.line > 0, `${figure.id}: exact source position`);
  assert.ok(figure.captionHtml && manuscript.includes(figure.captionHtml), `${figure.id}: caption math and prose are displayed`);
  for (const label of figure.labels) {
    assert.equal(paper.labels[label].kind, 'figure', `${figure.id}: reference type`);
    assert.equal(paper.labels[label].id, figure.id, `${figure.id}: reference target`);
  }
}
for (const reference of paper.references) {
  assert.equal(reference.targetKind, paper.labels[reference.label].kind, `${reference.label}: reference type agrees with its target`);
}

class Element {
  constructor(tag, className = '', text = '') {
    this.tagName = tag.toUpperCase();
    this.className = className;
    this.children = [];
    this.dataset = {};
    this.attributes = {};
    this.ownText = String(text ?? '');
  }
  append(...children) { this.children.push(...children); }
  get childNodes() { return this.children; }
  replaceChildren(...children) { this.children = [...children]; this.ownText = ''; }
  setAttribute(name, value) { this.attributes[name] = String(value); }
  get textContent() { return this.ownText + this.children.map((child) => typeof child === 'string' ? child : child.textContent).join(''); }
  set textContent(value) { this.ownText = String(value); this.children = []; }
  querySelector(selector) { return walk(this).find((el) => selector[0] === '.' && hasClass(el, selector.slice(1))) || null; }
}
function walk(element) {
  return [element, ...element.children.filter((child) => child instanceof Element).flatMap(walk)];
}
function hasClass(element, name) { return element.className.split(/\s+/).includes(name); }
function node(tag, className, text) { return new Element(tag, className, text); }
function action(label, className, callback) {
  const button = node('button', className, label);
  button.click = callback;
  return button;
}
function between(start, end) {
  const a = script.indexOf(start), b = script.indexOf(end, a);
  assert.ok(a >= 0 && b > a, `Rendering function markers exist: ${start}`);
  return script.slice(a, b);
}
const opened = [];
const elements = new Map(paper.statements.map((statement) => [statement.id, node('section', 'paper-statement')]));
const article = node('article');
article.contains = (element) => [...elements.values()].includes(element);
elements.set('paper-article', article);
const document = {
  baseURI: 'https://private.example/paper/',
  getElementById: (id) => elements.get(id),
  createTextNode: (text) => String(text),
};
const context = vm.createContext({
  paper, proof, document, URL, location: { origin: 'https://private.example' },
  node, action, icon: () => node('svg'), $: (id) => elements.get(id),
  pathOf: (value) => String(value ?? '').replace(/\\/g, '/'),
  openSource: (target) => opened.push(target),
  number: (value) => new Intl.NumberFormat('en').format(value),
  state: { modules: proof.modules, proof },
});
vm.runInContext(between('  function enhanceStatements(', '  function buildPaperSearch('), context);
vm.runInContext('enhanceStatements(paper)', context);

assert.equal(paper.statements.length, sourceStatementCount, 'The complete revised manuscript is present');
const anchors = new Map(paper.leanAnchors.map((anchor) => [anchor.id, anchor]));
let linkCount = 0;
for (const statement of paper.statements) {
  const expected = [...new Set(statement.leanAnchorIds || [])].map((id) => {
    assert.ok(anchors.has(id), `${statement.id}: indexed declaration ${id}`);
    const anchor = anchors.get(id);
    const module = modulesByPath.get(anchor.file);
    assert.ok(module, `${statement.id}: source file is in the published closure`);
    assert.ok(Number.isInteger(anchor.line) && anchor.line > 0 && anchor.line <= module.lineCount, `${statement.id}: source line is in range`);
    if (anchor.sourceSha256 && module.sha256) assert.equal(anchor.sourceSha256.toLowerCase(), module.sha256.toLowerCase(), `${statement.id}: paper and source index agree on the file hash`);
    return anchor;
  });
  const all = walk(elements.get(statement.id));
  const group = all.filter((el) => hasClass(el, 'statement-correspondence'));
  if (expected.length) {
    assert.equal(group.length, 1, `${statement.id}: exactly one correspondence group`);
    assert.ok(group[0].attributes['aria-label'].includes(String(statement.number)), `${statement.id}: accessible numbered group`);
  }
  const buttons = all.filter((el) => el.dataset.leanDeclaration);
  assert.deepEqual(buttons.map((el) => el.dataset.leanDeclaration), expected.map((anchor) => anchor.qualifiedName || anchor.name || anchor.id), `${statement.id}: all exact names remain visible and ordered`);
  const rows = all.filter((el) => hasClass(el, 'correspondence-item'));
  assert.deepEqual(rows.map((el) => el.dataset.leanRole), expected.map((anchor) => anchor.role || 'declaration'), `${statement.id}: roles are preserved`);
  expected.forEach((anchor, index) => {
    const button = buttons[index];
    assert.equal(button.attributes['aria-haspopup'], 'dialog');
    assert.equal(button.attributes['aria-controls'], 'source-dialog');
    assert.ok(button.textContent.includes(anchor.qualifiedName || anchor.name || anchor.id));
    if (anchor.note) assert.ok(group[0].textContent.includes(anchor.note), `${statement.id}: anchor note is visible`);
    button.click();
    assert.equal(opened.at(-1).file, anchor.file);
    assert.equal(opened.at(-1).path, anchor.file);
    assert.equal(opened.at(-1).line, anchor.line);
  });
  for (const note of statement.leanNotes || []) assert.ok(group[0].textContent.includes(note), `${statement.id}: composition note is visible`);
  linkCount += buttons.length;
}

// Pending or non-fresh records must not offer downloads that are not published.
elements.set('verification-content', node('div'));
elements.set('sidebar-status', node('span'));
const sidebar = node('a'); sidebar.append(node('span', 'status-dot'));
elements.set('sidebar-verification', sidebar);
vm.runInContext(between('  const safeUrl = ', '  // Manuscript HTML'), context);
vm.runInContext(between('  function yesNo(', '  function repositorySource('), context);
function verifyRecord(status, fresh) {
  context.record = {
    status, sourceClosureFreshlyBuilt: fresh, compilerExitCode: 0,
    modulesVerified: 543, auditedClosedTargets: 2, checkedUtc: '2026-10-01T12:00:00Z',
    certificateUrl: 'downloads/verification.json', buildLogUrl: 'downloads/verification-build.log',
    permittedAxioms: ['propext', 'Classical.choice', 'Quot.sound'],
  };
  vm.runInContext('renderVerification(record)', context);
  const root = elements.get('verification-content');
  const links = walk(root).filter((el) => el.tagName === 'A').map((el) => el.href);
  const published = status === 'verified' && fresh === true;
  assert.equal(links.some((href) => href.endsWith('/downloads/verification.json')), published);
  assert.equal(links.some((href) => href.endsWith('/downloads/verification-build.log')), published);
  if (!published) {
    assert.ok(root.textContent.includes('Prior record · modules verified'));
    assert.ok(root.textContent.includes('Prior record · recorded check'));
    assert.ok(root.textContent.includes(`current source index contains ${proof.modules.length} modules`));
  }
}
verifyRecord('pending', false);
verifyRecord('pending', true);
verifyRecord('verified', false);
verifyRecord('verified', true);

context.record = {
  status: 'incrementally-verified', sourceClosureFreshlyBuilt: false, compilerExitCode: 0,
  modulesVerified: proof.modules.length, modulesReused: proof.modules.length - 1,
  warningsAsErrors: true, warningCount: 0, literalStatementChecksPassed: true,
  certificateUrl: 'downloads/verification.json', buildLogUrl: 'downloads/verification-build.log',
};
vm.runInContext('renderVerification(record)', context);
const incrementalPanel = elements.get('verification-content');
assert.ok(incrementalPanel.textContent.includes('Incremental build verified'));
assert.ok(walk(incrementalPanel).some((element) => element.href?.endsWith('/downloads/verification.json')));
context.record.warningCount = 1;
vm.runInContext('renderVerification(record)', context);
assert.ok(incrementalPanel.textContent.includes('Final verification pending'));

vm.runInContext(between('  function repositorySource(', '  function resolveSource('), context);
const sourceCommit = 'a'.repeat(40);
context.state.proof = { repository: { ...proof.repository, commit: sourceCommit } };
const sourceLink = vm.runInContext("repositorySource('GinibreProducts/Main/Theorem.lean', 85)", context);
assert.ok(sourceLink.endsWith(`/blob/${sourceCommit}/GinibreProducts/Main/Theorem.lean#L85`));
context.state.proof = proof;

// A source-continuity record retains the prior evidence without claiming a new build.
const indexedModules = context.state.modules;
context.state.modules = Array.from({ length: 578 }, () => ({}));
function verifyPreviousRecord(unchanged, fresh = false) {
  context.record = {
    status: 'previously-verified', sourceClosureFreshlyBuilt: fresh,
    mainProofSourceClosureUnchanged: unchanged, mainProofModules: 539,
    compilerExitCode: 0, modulesVerified: 580, auditedClosedTargets: 2,
    checkedUtc: '2026-10-19T01:58:51Z',
    certificateUrl: 'downloads/verification.json', buildLogUrl: 'downloads/verification-build.log',
    priorCertificateUrl: 'downloads/previous-verification.json',
    priorBuildLogUrl: 'downloads/previous-verification-build.log',
  };
  vm.runInContext('renderVerification(record)', context);
  const root = elements.get('verification-content');
  const links = walk(root).filter((el) => el.tagName === 'A');
  const inherited = unchanged === true && fresh === false;
  assert.equal(elements.get('sidebar-status').textContent, inherited ? 'Previously verified' : 'Verification pending');
  assert.ok(!root.textContent.includes('Build verified'), 'A non-fresh record never claims a new verified build');
  assert.equal(links.some((el) => el.href.endsWith('/downloads/previous-verification.json')), inherited);
  assert.equal(links.some((el) => el.href.endsWith('/downloads/previous-verification-build.log')), inherited);
  if (inherited) {
    assert.ok(root.textContent.includes('Previous verification retained'));
    assert.ok(root.textContent.includes('New declarations were checked separately'));
    assert.ok(root.textContent.includes('current source index contains 578 modules'));
    assert.ok(root.textContent.includes('539-module main proof source closure for trace comparison is unchanged'));
    const terms = root.querySelector('.verification-table').children;
    const rows = new Map(Array.from({ length: terms.length / 2 }, (_, i) => [terms[2 * i].textContent, terms[2 * i + 1].textContent]));
    assert.equal(rows.get('Current modules indexed'), '578');
    assert.equal(rows.get('Prior record · modules verified'), '580');
    assert.equal(rows.get('Source closure freshly built'), 'No');
    assert.ok(links.find((el) => el.href.endsWith('/downloads/previous-verification.json')).textContent.includes('Previous verification certificate'));
    assert.ok(links.find((el) => el.href.endsWith('/downloads/previous-verification-build.log')).textContent.includes('Previous verification build log'));
    assert.ok(hasClass(sidebar.querySelector('.status-dot'), 'prior'));
  } else {
    assert.ok(root.textContent.includes('Final verification pending'), 'An invalid inheritance flag falls back to pending');
    assert.ok(hasClass(sidebar.querySelector('.status-dot'), 'pending'));
  }
}
verifyPreviousRecord(true);
verifyPreviousRecord(false);
verifyPreviousRecord(undefined);
verifyPreviousRecord(true, true);
context.state.modules = indexedModules;

const checkedCommit = 'b'.repeat(40);
context.record = {
  status: 'previously-verified', sourceClosureFreshlyBuilt: false,
  sourceOnlyCleanup: true, compilerExitCode: 0, previousSourceCommit: checkedCommit,
  certificateUrl: 'downloads/verification.json', buildLogUrl: 'downloads/verification-build.log',
};
vm.runInContext('renderVerification(record)', context);
assert.ok(incrementalPanel.textContent.includes('Unused declarations were removed after the check'));
assert.ok(!incrementalPanel.textContent.includes('main proof source closure is unchanged'));
assert.ok(walk(incrementalPanel).some((element) => element.href?.endsWith(`/commit/${checkedCommit}`)));
assert.ok(walk(incrementalPanel).some((element) => element.href?.endsWith('/downloads/verification.json')));
context.record.previousSourceCommit = proof.repository.commit;
vm.runInContext('renderVerification(record)', context);
assert.ok(incrementalPanel.textContent.includes('Final verification pending'));

// Deep links select their owning section immediately and keep it selected
// while smooth scrolling crosses earlier headings, including stale IO delivery.
const toc = node('nav');
const tocLinks = ['paper', 'abstract', ...paper.toc.map((entry) => entry.id)].map((id) => {
  const link = node('a');
  link.dataset.anchor = id;
  link.classList = { toggle: (_name, active) => { link.active = active; } };
  link.removeAttribute = (name) => { delete link.attributes[name]; };
  return link;
});
toc.querySelectorAll = () => tocLinks;
elements.set('paper-toc', toc);
elements.set('view-paper', article);
elements.set('view-lean', node('section'));
elements.set('view-verification', node('section'));
for (const entry of paper.toc) {
  const heading = node('h2'); heading.id = entry.id;
  elements.set(entry.id, heading);
}
const statement = paper.statements.find((item) => item.id === 'thm:ft-uniform-tail');
assert.ok(statement, 'The reported deep-link regression target exists');
const target = elements.get(statement.id);
target.closest = () => ({ dataset: { paperSection: statement.sectionId } });
target.classList = { add() {}, remove() {} };
let scrolled = false;
target.scrollIntoView = () => { scrolled = true; };
document.querySelectorAll = () => [];
const listeners = new Map(), timers = new Map(), frames = [];
let timerId = 0, clock = 0, observerCallback;
const window = {
  scrollY: 0, IntersectionObserver: true, scrollTo() {},
  addEventListener: (type, fn) => { if (!listeners.has(type)) listeners.set(type, new Set()); listeners.get(type).add(fn); },
  removeEventListener: (type, fn) => listeners.get(type)?.delete(fn),
};
Object.assign(context, {
  window, performance: { now: () => clock }, closeContents() {},
  setTimeout: (fn, delay) => { const id = ++timerId; timers.set(id, { fn, delay }); return id; },
  clearTimeout: (id) => timers.delete(id), requestAnimationFrame: (fn) => frames.push(fn),
  IntersectionObserver: class {
    constructor(fn) { observerCallback = fn; }
    disconnect() {} observe() {}
  },
});
Object.assign(context.state, { paper, view: 'paper', paperScroll: 0, tocNavigation: null, tocSettledAt: 0 });
context.location.hash = '#' + encodeURIComponent(statement.id);
vm.runInContext(between('  function observeSections(', '  function renderExplorer('), context);
vm.runInContext('observeSections(); handleRoute()', context);
while (frames.length) frames.shift()();
const activeToc = () => tocLinks.filter((link) => link.active).map((link) => link.dataset.anchor);
assert.ok(scrolled, 'Direct statement hash triggers the actual scroll path');
assert.deepEqual(activeToc(), [statement.sectionId], 'Deep-link ownership selects its section immediately');
const earlierHeading = elements.get(paper.toc[0].id);
const intermediate = { isIntersecting: true, time: 100, target: earlierHeading, boundingClientRect: { top: 100 } };
observerCallback([intermediate]);
assert.deepEqual(activeToc(), [statement.sectionId], 'Intermediate headings cannot overwrite the smooth-scroll destination');
clock = 500;
for (const fn of [...listeners.get('scrollend')]) fn();
assert.equal(context.state.tocNavigation, null, 'Scroll completion releases the navigation lock');
observerCallback([intermediate]);
assert.deepEqual(activeToc(), [statement.sectionId], 'Queued earlier observer entries remain ignored after completion');
observerCallback([{ ...intermediate, time: 600 }]);
assert.deepEqual(activeToc(), [earlierHeading.id], 'Normal section tracking resumes for later manual scrolling');
vm.runInContext('handleRoute()', context);
while (frames.length) frames.shift()();
clock = 800;
const idleFallback = [...timers.values()].find((timer) => timer.delay === 180);
assert.ok(idleFallback, 'Scroll completion has an idle fallback');
idleFallback.fn();
assert.equal(context.state.tocNavigation, null, 'Idle fallback releases the lock without a scrollend event');
assert.deepEqual(activeToc(), [statement.sectionId], 'Idle fallback keeps the destination section selected');
vm.runInContext('handleRoute()', context);
while (frames.length) frames.shift()();
context.location.hash = '#verification';
vm.runInContext('handleRoute()', context);
assert.equal(context.state.tocNavigation, null, 'Changing views cancels a pending scroll lock');
assert.deepEqual(activeToc(), [], 'A non-paper view clears the contents highlight');
console.log(`PASS: ${paper.statements.length}/${sourceStatementCount} actual manuscript anchors, ${paper.figures.length}/${sourceFigureCount} registered illustrations, ${linkCount} exact source links with published locations/hashes, roles/notes/source actions, fresh/pending and inherited-verification gates, and deep-link TOC navigation.`);

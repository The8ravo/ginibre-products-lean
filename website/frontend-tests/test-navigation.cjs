'use strict';

// Exercise the real navigation lookup/render/route functions and the bundled
// KaTeX renderer. No browser, network access, or installed packages are needed.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const crypto = require('node:crypto');
const dist = path.resolve(__dirname, '../dist');
const script = fs.readFileSync(path.join(dist, 'app.js'), 'utf8');
const html = fs.readFileSync(path.join(dist, 'index.html'), 'utf8');
const paper = JSON.parse(fs.readFileSync(path.join(dist, 'paper.json'), 'utf8'));
const proof = JSON.parse(fs.readFileSync(path.join(dist, 'proof-data.json'), 'utf8'));
const katex = require(path.join(dist, 'vendor/katex/katex.min.js'));
function between(start, end) {
  const a = script.indexOf(start), b = script.indexOf(end, a);
  assert.ok(a >= 0 && b > a, `Function markers exist: ${start}`);
  return script.slice(a, b);
}

class Element {
  constructor(tag, className = '', text = '') {
    this.tagName = tag.toUpperCase(); this.className = className;
    this.children = []; this.dataset = {}; this.attributes = {};
    this.ownText = String(text ?? ''); this.open = false; this.value = '';
    this.isConnected = true; this.style = {};
    this.classList = {
      add: (name) => { if (!this.matches('.' + name)) this.className += ' ' + name; },
      remove: (name) => { this.className = this.className.split(/\s+/).filter((x) => x !== name).join(' '); },
    };
  }
  append(...children) { this.children.push(...children); }
  replaceChildren(...children) { this.children = [...children]; this.ownText = ''; }
  setAttribute(name, value) { this.attributes[name] = String(value); }
  removeAttribute(name) { delete this.attributes[name]; }
  getAttribute(name) { return this.attributes[name] ?? null; }
  get childNodes() { return this.children; }
  get textContent() { return this.ownText + this.children.map((x) => typeof x === 'string' ? x : x.textContent).join(''); }
  set textContent(value) { this.ownText = String(value); this.children = []; }
  matches(selector) {
    const compound = /^([a-z]+)?\.([\w-]+)$/i.exec(selector);
    if (compound) return (!compound[1] || this.tagName === compound[1].toUpperCase()) && this.className.split(/\s+/).includes(compound[2]);
    return this.tagName === selector.toUpperCase();
  }
  querySelectorAll(selector) { return walk(this).slice(1).filter((el) => el.matches(selector)); }
  querySelector(selector) { return this.querySelectorAll(selector)[0] || null; }
  contains(element) { return walk(this).includes(element); }
  showModal() { this.open = true; }
  close() { this.open = false; }
  focus() { document.activeElement = this; }
}
function walk(el) { return [el, ...el.children.filter((x) => x instanceof Element).flatMap(walk)]; }
const node = (tag, className, text) => new Element(tag, className, text);
function action(label, className, callback) { const button = node('button', className, label); button.click = callback; return button; }
const elements = new Map();
for (const id of ['paper-article', 'correspondence-dialog', 'correspondence-detail', 'correspondence-kicker',
  'correspondence-title', 'correspondence-description', 'correspondence-back', 'notation-index',
  'notation-search', 'notation-count', 'notation-results', 'source-dialog', 'search-dialog', 'notation-key', 'main-content', 'symbol-tooltip']) {
  elements.set(id, node(id.includes('dialog') ? 'dialog' : 'div'));
}
const document = { activeElement: elements.get('notation-key'), body: node('body'), getElementById: (id) => elements.get(id) };
const routeCalls = [], opened = [], scrolled = [], renderedMath = [], selected = [];
const location = { hash: '#paper', href: 'https://private.example/#paper' };
const history = { state: null };
const context = vm.createContext({
  document, location, history, Map, Set, Number, console,
  state: { correspondenceIndex: null, byDeclaration: new Map(), view: 'paper', paperScroll: 0 },
  node, action, icon: () => node('svg'), $: (id) => elements.get(id),
  pathOf: (value) => String(value ?? '').replace(/\\/g, '/'),
  renderMath: (element) => renderedMath.push(element.textContent),
  navigateReaderFragment: (fragment) => routeCalls.push(fragment),
  activateView: (view) => { context.state.view = view; selected.push(view); },
  closeDialogForRoute: (dialog) => { if (dialog?.open) dialog.close(); },
  closeNavigationDialogs: () => {},
  openSource: (target) => opened.push(target),
  scrollCorrespondenceTarget: (kind, entry, preserve) => scrolled.push({ kind, entry, preserve }),
  window: { scrollY: 731, innerWidth: 400, innerHeight: 800, scrollTo: (options) => scrolled.push(options) },
  toast: () => {},
});
vm.runInContext(between('  function symbolFragment(', '  function renderMath('), context);
vm.runInContext(between('  function enhanceEquations(', '  function observeSections('), context);
vm.runInContext(between('  function appendCorrespondenceDeclarations(', '  function scrollCorrespondenceTarget('), context);

const sourceAnchors = paper.leanAnchors.slice(0, 3);
assert.equal(sourceAnchors.length, 3, 'Published manuscript supplies exact source fixtures');
const fixtures = {
  leanAnchors: sourceAnchors.map((anchor, i) => ({ ...anchor, role: ['definition', 'component', 'proof'][i] })),
  symbols: [
    { id: 'audited-definition', tex: '\\mathcal A', title: 'Fixture defined object', note: 'A precise definition note.', role: 'definition',
      leanAnchorIds: [sourceAnchors[0].id], qualifiedNames: [sourceAnchors[0].qualifiedName], occurrenceCount: 4 },
    { id: 'audited-component', tex: '\\mathcal B', title: 'Fixture formal component', note: 'This notation is represented by a component theorem.', role: 'component',
      leanAnchorIds: [sourceAnchors[1].id], qualifiedNames: [sourceAnchors[1].qualifiedName], occurrenceCount: 2 },
  ],
  equationLinks: [
    { id: 'fixture-numbered', label: 'fixture:identity', number: '3.2', equationId: 'fixture-equation-row', role: 'identity', note: 'The equation needs both exact components.',
      leanAnchorIds: sourceAnchors.slice(0, 2).map((a) => a.id), qualifiedNames: sourceAnchors.slice(0, 2).map((a) => a.qualifiedName) },
    { id: 'fixture-unnumbered', label: 'defining-display-fixture', number: null, equationId: 'fixture-defining-row', role: 'definition', note: 'An unnumbered defining display.',
      leanAnchorIds: [sourceAnchors[2].id], qualifiedNames: [sourceAnchors[2].qualifiedName] },
  ],
};
const index = context.createCorrespondenceIndex(fixtures);
context.state.correspondenceIndex = index;
assert.equal(context.symbolFragment(fixtures.symbols[0]), '#symbol-audited-definition');
assert.equal(context.symbolFragment(fixtures.symbols[1]), '#symbol-audited-component');
assert.equal(context.symbolFragment({ id: 'x' }), '#symbol-x');
assert.equal(context.symbolFragment({ id: 'symbol-x' }), '#symbol-symbol-x', 'Fragment prefix is unconditional, matching the generator');
const prefixIndex = context.createCorrespondenceIndex({ symbols: [{ id: 'x' }, { id: 'symbol-x' }] });
assert.equal(prefixIndex.symbolsByFragment.size, 2, 'x and symbol-x cannot collide');
assert.equal(prefixIndex.symbolsByFragment.get('#symbol-x').id, 'x');
assert.equal(prefixIndex.symbolsByFragment.get('#symbol-symbol-x').id, 'symbol-x');
assert.equal(context.symbolFragment({ id: 'a?redirect=https://elsewhere.test' }), null);
assert.equal(context.symbolFragment({ id: '' }), null);
assert.equal(index.symbolsByFragment.get('#symbol-audited-definition'), fixtures.symbols[0]);
assert.equal(index.equationsByLabel.get('fixture:identity'), fixtures.equationLinks[0]);
const targets = context.correspondenceTargets(fixtures.equationLinks[0]);
assert.deepEqual(Array.from(targets, (a) => a.qualifiedName), sourceAnchors.slice(0, 2).map((a) => a.qualifiedName), 'IDs and exact names deduplicate without dropping components');
assert.equal(context.correspondenceTargets({ qualifiedNames: [sourceAnchors[0].qualifiedName.split('.').at(-1)] }).length, 0, 'Short names never select a different declaration');

// Trust must remain a predicate, not generic true or a scheme-based allowlist.
const goodHref = '#symbol-audited-definition';
assert.equal(context.trustedMathHref({ command: '\\href', url: goodHref }), true);
for (const url of ['javascript:alert(1)', 'https://elsewhere.test/', '#symbol-unmapped', '#symbol-audited-definition?x=1',
  'https://private.example/#symbol-audited-definition', '#symbol-%61udited-definition', '#lean/decl/' + sourceAnchors[0].qualifiedName]) {
  assert.equal(context.trustedMathHref({ command: '\\href', url }), false, `Untrusted KaTeX href: ${url}`);
  const output = katex.renderToString(`\\href{${url}}{x}`, { strict: 'ignore', trust: (value) => context.trustedMathHref(value) });
  assert.equal(/<a\b[^>]*href=/.test(output), false, 'Rejected href cannot create an HTML link');
}
for (const command of ['\\url', '\\htmlClass', '\\includegraphics', '\\htmlStyle']) {
  assert.equal(context.trustedMathHref({ command, url: goodHref }), false, `Only the href command is trusted: ${command}`);
}
const trustedOutput = katex.renderToString(`\\href{${goodHref}}{\\alpha_K}`, { trust: (value) => context.trustedMathHref(value) });
assert.ok(trustedOutput.includes(`<a href="${goodHref}">`), 'Current symbol href survives actual KaTeX rendering');

// KaTeX normally hides every visual link from assistive technology. Expose
// just the mapped links while retaining the full MathML equation separately.
const visual = node('span', 'katex-html'), base = node('span', 'katex-base');
const normalMath = node('span', 'mord', 'unlinked term'), mathLink = node('a');
mathLink.setAttribute('href', goodHref);
mathLink.closest = (selector) => selector === '.katex-html' ? visual : null;
mathLink.getBoundingClientRect = () => ({ left: 310, top: 40, bottom: 60 });
base.append(normalMath, mathLink); visual.append(base); visual.setAttribute('aria-hidden', 'true');
const mathmlLink = node('msub'); mathmlLink.setAttribute('href', goodHref);
const symbolHost = { querySelectorAll: (selector) => selector === 'a[href]' ? [mathLink] : selector === '.katex-mathml [href]' ? [mathmlLink] : [] };
context.enhanceSymbolLinks(symbolHost);
assert.ok(mathLink.matches('a.symbol-link'));
assert.equal(mathLink.attributes['aria-controls'], 'correspondence-dialog');
assert.equal(visual.getAttribute('aria-hidden'), null);
assert.equal(base.getAttribute('aria-hidden'), null);
assert.equal(normalMath.getAttribute('aria-hidden'), 'true');
assert.equal(mathLink.getAttribute('aria-hidden'), null);
assert.equal(mathmlLink.getAttribute('href'), null, 'MathML remains readable without a duplicate hidden link');
const tooltip = elements.get('symbol-tooltip'); tooltip.offsetWidth = 200; tooltip.offsetHeight = 32;
context.showSymbolTooltip(mathLink);
assert.equal(tooltip.hidden, false);
assert.ok(tooltip.textContent.includes(fixtures.symbols[0].title));
assert.equal(tooltip.style.left, '190px', 'Tooltip stays inside the narrow viewport');
assert.equal(mathLink.attributes['aria-describedby'], 'symbol-tooltip');
context.hideSymbolTooltip();
assert.equal(tooltip.hidden, true);
assert.equal(mathLink.getAttribute('aria-describedby'), null);

// Details show the recorded note/role and every exact source target.
context.showCorrespondence('equation', fixtures.equationLinks[0]);
let detail = elements.get('correspondence-detail');
assert.ok(detail.textContent.includes('Identity'));
assert.ok(detail.textContent.includes(fixtures.equationLinks[0].note));
assert.equal(walk(detail).find((el) => el.dataset.correspondenceRole)?.dataset.correspondenceRole, 'identity');
let buttons = walk(detail).filter((el) => el.dataset.leanDeclaration);
assert.deepEqual(buttons.map((el) => el.dataset.leanDeclaration), sourceAnchors.slice(0, 2).map((a) => a.qualifiedName));
for (const [i, button] of buttons.entries()) {
  assert.equal(button.attributes['aria-controls'], 'source-dialog');
  assert.equal(button.attributes['aria-haspopup'], 'dialog');
  assert.ok(detail.textContent.includes(`${sourceAnchors[i].file}:${sourceAnchors[i].line}`));
  button.click();
  assert.equal(routeCalls.at(-1), '#lean/decl/' + encodeURIComponent(sourceAnchors[i].qualifiedName));
}
context.showCorrespondence('symbol', fixtures.symbols[1]);
assert.equal(elements.get('correspondence-kicker').textContent, 'Notation correspondence');
assert.ok(detail.textContent.includes('Component'), 'A component symbol is not mislabeled as a definition');
assert.ok(detail.textContent.includes(fixtures.symbols[1].note));
context.showCorrespondence('equation', fixtures.equationLinks[1]);
assert.equal(elements.get('correspondence-title').textContent, 'Displayed equation', 'Unnumbered display does not acquire a manuscript number');

// One equation button per exact displayed row, with no statement-footer change.
const article = elements.get('paper-article');
for (const entry of fixtures.equationLinks) {
  const row = node('div', 'equation-row'); elements.set(entry.equationId, row); article.append(row);
}
context.enhanceEquations(fixtures);
context.enhanceEquations(fixtures);
for (const entry of fixtures.equationLinks) {
  const row = elements.get(entry.equationId);
  const found = walk(row).filter((el) => el.className === 'equation-correspondence');
  assert.equal(found.length, 1, 'Re-enhancement cannot duplicate equation controls');
  assert.equal(found[0].dataset.equationLabel, entry.label);
  assert.equal(found[0].attributes['aria-controls'], 'correspondence-dialog');
  found[0].click();
  assert.equal(routeCalls.at(-1), '#equation-' + encodeURIComponent(entry.label));
}
context.showCorrespondence('index');
assert.ok(elements.get('notation-results').textContent.includes(fixtures.symbols[0].title));
assert.ok(elements.get('notation-results').textContent.includes('Equation (3.2)'));
let searchButtons = walk(elements.get('notation-results')).filter((el) => el.className === 'notation-entry');
assert.deepEqual(searchButtons.map((button) => button.attributes['aria-label']), [
  'Fixture defined object — Definition', 'Fixture formal component — Component',
  'Equation (3.2) — Identity', 'Displayed equation — Definition',
], 'Every glossary and equation result has a concise explicit accessible name');
elements.get('notation-search').value = 'component theorem';
context.renderNotationIndex();
assert.equal(elements.get('notation-count').textContent, '1 symbol · 0 equations', 'Glossary searches notes as well as symbols');
assert.ok(elements.get('notation-results').textContent.includes(fixtures.symbols[1].title));
searchButtons = walk(elements.get('notation-results')).filter((el) => el.className === 'notation-entry');
assert.equal(searchButtons[0].attributes['aria-label'], 'Fixture formal component — Component', 'Live filtering retains the accessible popup-button name');
elements.get('notation-search').value = sourceAnchors[2].qualifiedName;
context.renderNotationIndex();
assert.equal(elements.get('notation-count').textContent, '0 symbols · 1 equation', 'Equation index searches full source names');

const relevanceEntries = [
  { id: 'upsilon-fixture', tex: '\\Upsilon', title: 'Ribbon map', role: 'definition' },
  { id: 'psi-note-fixture', tex: 'z', title: 'Auxiliary object', note: 'Uses psi in an explanatory note.', role: 'definition' },
  { id: 'psi-title-fixture', tex: '\\omega', title: 'Psi comparison', role: 'component' },
  { id: 'psi-name-fixture', tex: 'w', title: 'Another object', qualifiedNames: ['GinibreProducts.psiKernel'], role: 'component' },
  { id: 'psi-fixture', tex: '\\psi_K', title: 'Singular kernel', role: 'definition' },
];
assert.deepEqual(Array.from(context.matchingCorrespondences(relevanceEntries, 'symbol', ''), (entry) => entry.id), relevanceEntries.map((entry) => entry.id), 'No query preserves the full reviewed index order');
assert.deepEqual(Array.from(context.matchingCorrespondences(relevanceEntries, 'symbol', 'psi'), (entry) => entry.id), [
  'psi-fixture', 'psi-title-fixture', 'psi-name-fixture', 'upsilon-fixture', 'psi-note-fixture',
], 'An exact psi command wins over Upsilon; title/name hits win over incidental notes, without dropping fallback results');
context.state.correspondenceIndex = context.createCorrespondenceIndex({ symbols: relevanceEntries });
elements.get('notation-search').value = 'psi';
context.renderNotationIndex();
searchButtons = walk(elements.get('notation-results')).filter((el) => el.className === 'notation-entry');
assert.deepEqual(searchButtons.map((button) => button.dataset.correspondenceId), [
  'psi-fixture', 'psi-title-fixture', 'psi-name-fixture', 'upsilon-fixture', 'psi-note-fixture',
], 'The actual live result renderer applies relevance ordering');
assert.equal(searchButtons[0].attributes['aria-label'], 'Singular kernel — Definition');
assert.ok(searchButtons.every((button) => button.attributes['aria-label'] && button.attributes['aria-haspopup'] === 'dialog'), 'Every filtered popup result has an accessible name');
assert.equal(elements.get('notation-count').textContent, '5 symbols · 0 equations');
context.state.correspondenceIndex = index;

// The PDF routes resolve exact anchors, keeping paths, lines and hashes intact.
vm.runInContext(between('  function handleRoute(', '  function renderExplorer('), context);
history.state = { readerPaperScroll: 731 };
location.hash = '#lean/decl/' + encodeURIComponent(sourceAnchors[1].qualifiedName);
context.handleRoute();
assert.equal(opened.at(-1).qualifiedName, sourceAnchors[1].qualifiedName);
assert.equal(opened.at(-1).path, sourceAnchors[1].file);
assert.equal(opened.at(-1).line, sourceAnchors[1].line);
assert.equal(opened.at(-1).sourceSha256, sourceAnchors[1].sourceSha256);
assert.ok(scrolled.some((x) => x.top === 731), 'A source route retains the recorded reader scroll');
history.state = null;
location.hash = '#symbol-audited-component';
context.handleRoute();
assert.ok(detail.textContent.includes(fixtures.symbols[1].note));
location.hash = '#equation-' + encodeURIComponent(fixtures.equationLinks[0].label);
context.handleRoute();
assert.ok(detail.textContent.includes(fixtures.equationLinks[0].note));
assert.equal(scrolled.at(-1).entry, fixtures.equationLinks[0]);
assert.equal(scrolled.at(-1).preserve, false, 'An external equation hash can locate its exact row');

// Overlay history uses pushState so symbol clicks do not cause a native jump.
vm.runInContext(between('  function navigateReaderFragment(', '  function closeDialogForRoute('), context);
const historyActions = [];
history.state = null; location.hash = '#section-2'; context.state.view = 'paper';
history.replaceState = (value, _title, url) => { history.state = value; historyActions.push(['replace', value, url]); };
history.pushState = (value, _title, url) => { history.state = value; location.hash = url; historyActions.push(['push', value, url]); };
context.handleRoute = (options) => routeCalls.push(options);
context.navigateReaderFragment('#symbol-audited-definition', elements.get('notation-key'));
assert.equal(historyActions[0][1].readerPaperScroll, 731);
assert.equal(historyActions[1][0], 'push');
assert.equal(history.state.readerOverlayDepth, 1);
assert.equal(routeCalls.at(-1).preserveScroll, true);
context.navigateReaderFragment('#lean/decl/' + encodeURIComponent(sourceAnchors[0].qualifiedName), elements.get('notation-key'));
assert.equal(history.state.readerOverlayDepth, 2);
vm.runInContext(between('  function closeDialogForRoute(', '  function appendCorrespondenceDeclarations('), context);
history.go = (delta) => historyActions.push(['go', delta]);
context.state.correspondenceRoute = '#symbol-audited-definition';
location.hash = context.state.correspondenceRoute;
history.state = { readerOverlay: location.hash, readerOverlayDepth: 3 };
context.restoreReaderRoute('correspondence');
assert.deepEqual(historyActions.at(-1), ['go', -3], 'Closing correspondence returns past nested index entries');
context.state.sourceNavigationHash = '#lean/decl/' + encodeURIComponent(sourceAnchors[0].qualifiedName);
location.hash = context.state.sourceNavigationHash;
history.state = { readerOverlay: location.hash, readerOverlayDepth: 3 };
context.restoreReaderRoute('source');
assert.deepEqual(historyActions.at(-1), ['go', -1], 'Closing source returns to its correspondence');
history.state = null;
context.restoreReaderRoute('source');
assert.equal(historyActions.at(-1)[2], '#paper', 'A directly loaded source route closes without leaving the site');
context.focusReaderReturn(document.body);
assert.equal(document.activeElement, elements.get('notation-key'), 'Direct PDF routes have a usable focus return');
const closedDialog = node('dialog'), staleButton = node('button');
staleButton.closest = (selector) => selector === 'dialog' ? closedDialog : null;
context.focusReaderReturn(staleButton);
assert.equal(document.activeElement, elements.get('notation-key'), 'Focus never returns into a closed dialog');
const realTrigger = node('a');
context.focusReaderReturn(realTrigger);
assert.equal(document.activeElement, realTrigger, 'A connected reader link gets focus back');

assert.equal((html.match(/id="correspondence-dialog"/g) || []).length, 1, 'Exactly one correspondence dialog');
assert.ok(html.includes('aria-labelledby="correspondence-title" aria-describedby="correspondence-description"'));
assert.ok(html.includes('id="notation-key" href="#notation"'));
assert.ok(script.includes("window.addEventListener('hashchange', handleRoute)"));
assert.ok(script.includes('restoreReaderRoute(\'source\')'));
assert.ok(script.includes('focusReaderReturn(state.correspondenceFocus)'));
assert.ok(script.includes('visualContainers.forEach(exposeLinks)'), 'Visual symbol links are accessible despite KaTeX hidden visual markup');
assert.ok(!between('  function enhanceStatements(', '  function buildPaperSearch(').includes('enhanceEquations'), 'Statement renderer extraction boundary stays unchanged');

// Validate the real mappings whenever the source generator has supplied them.
const realIndex = context.createCorrespondenceIndex(paper);
const manuscript = (paper.abstractHtml || '') + (paper.sections || []).map((section) => section.html).join('\n');
const modulesByPath = new Map(proof.modules.map((module) => [module.path, module]));
const checkedFiles = new Map();
let actualTargets = 0;
for (const [kind, entries] of [['symbol', realIndex.symbols], ['equation', realIndex.equations]]) {
  for (const entry of entries) {
    assert.ok((kind === 'symbol' ? ['definition', 'component'] : ['definition', 'identity', 'component', 'proof']).includes(entry.role), `${entry.id}: recorded correspondence role`);
    const resolved = context.correspondenceTargets(entry, realIndex);
    assert.ok(resolved.length, `${entry.id}: at least one exact declaration`);
    for (const id of entry.leanAnchorIds || []) assert.ok(realIndex.anchorsById.has(id), `${entry.id}: exact anchor ${id}`);
    for (const name of entry.qualifiedNames || []) assert.ok(realIndex.anchorsByName.has(name), `${entry.id}: exact declaration ${name}`);
    if (kind === 'equation') assert.equal((manuscript.match(new RegExp(`id="${entry.equationId.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}"`, 'g')) || []).length, 1, `${entry.label}: exact displayed equation row`);
    else if (entry.occurrenceCount > 0) assert.ok(manuscript.includes(context.symbolFragment(entry)), `${entry.id}: rendered manuscript symbol href`);
    for (const anchor of resolved) {
      const module = modulesByPath.get(anchor.file);
      assert.ok(module, `${anchor.qualifiedName}: source belongs to published module index`);
      assert.ok(module.declarations.some((decl) => decl.name === anchor.qualifiedName && decl.line === anchor.line), `${anchor.qualifiedName}: exact declaration and line`);
      assert.equal(anchor.sourceSha256, module.sha256, `${anchor.qualifiedName}: source hash agrees with module index`);
      if (!checkedFiles.has(anchor.file)) checkedFiles.set(anchor.file, crypto.createHash('sha256').update(fs.readFileSync(path.join(dist, 'sources', anchor.file))).digest('hex'));
      assert.equal(checkedFiles.get(anchor.file), anchor.sourceSha256, `${anchor.qualifiedName}: published source bytes match the retained hash`);
      actualTargets++;
    }
  }
}
console.log(`PASS: exact navigation lookup, safe KaTeX hrefs, component/definition roles, all declaration buttons, searchable index, equation controls, PDF routes and scroll/history; ${realIndex.symbols.length} actual symbols, ${realIndex.equations.length} actual equations, ${actualTargets} source targets checked${actualTargets ? '' : ' (generator mappings not yet present; synthetic route fixtures exercised)'}.`);

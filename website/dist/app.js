(() => {
  'use strict';

  const $ = (id) => document.getElementById(id);
  const state = {
    paper: null, proof: null, verification: null, view: 'paper',
    modules: [], declarations: [], byModule: new Map(), byPath: new Map(),
    byDeclaration: new Map(), paperSearch: [], selectedModule: '',
    declarationLimit: 60, sourceCache: new Map(), sourceText: '', sourceRequest: 0,
    observer: null, toastTimer: null, paperScroll: 0, sourceFocus: null,
    tocNavigation: null, tocSettledAt: 0,
  };
  const number = (value) => new Intl.NumberFormat('en').format(value);
  const cleanText = (value) => String(value ?? '').replace(/\s+/g, ' ').trim();
  const shortModule = (value) => String(value ?? '').replace(/^GinibreProducts\./, '');
  const pathOf = (value) => {
    const path = String(value ?? '').replace(/\\/g, '/');
    const start = path.indexOf('GinibreProducts/');
    if (start >= 0) return path.slice(start);
    if (/^[A-Za-z]:\//.test(path) || path.startsWith('/Users/') || path.startsWith('/home/')) {
      return path.split('/').pop() || '';
    }
    return path.replace(/^\.\//, '').replace(/^sources\//, '');
  };
  const node = (tag, className, text) => {
    const el = document.createElement(tag);
    if (className) el.className = className;
    if (text !== undefined && text !== null) el.textContent = String(text);
    return el;
  };
  const icon = (kind) => {
    const svg = document.createElementNS('http://www.w3.org/2000/svg', 'svg');
    svg.setAttribute('viewBox', '0 0 24 24');
    svg.setAttribute('fill', 'none');
    svg.setAttribute('aria-hidden', 'true');
    const path = document.createElementNS('http://www.w3.org/2000/svg', 'path');
    path.setAttribute('d', kind === 'check' ? 'm5 12 4 4L19 6' : kind === 'clock' ? 'M12 7v5l3 2M21 12a9 9 0 1 1-18 0 9 9 0 0 1 18 0' : 'm9 6-6 6 6 6m6-12 6 6-6 6');
    svg.append(path);
    return svg;
  };
  const action = (label, className, callback) => {
    const button = node('button', className, label);
    button.type = 'button';
    button.addEventListener('click', callback);
    return button;
  };
  const debounce = (fn, delay = 150) => {
    let timer;
    return (...args) => { clearTimeout(timer); timer = setTimeout(() => fn(...args), delay); };
  };
  const safeUrl = (value, localOnly = false) => {
    if (typeof value !== 'string' || !value.trim()) return null;
    try {
      const url = new URL(value, document.baseURI);
      if (!['http:', 'https:'].includes(url.protocol)) return null;
      if (localOnly && url.origin !== location.origin) return null;
      return url;
    } catch { return null; }
  };

  // Manuscript HTML is data, not executable page markup. Preserve its semantic
  // structure and exact anchors while rejecting scripts, event handlers and styles.
  const allowedTags = new Set(['A','ABBR','ARTICLE','ASIDE','B','BLOCKQUOTE','BR','CAPTION','CITE','CODE','COL','COLGROUP','DD','DEL','DETAILS','DFN','DIV','DL','DT','EM','FIGCAPTION','FIGURE','H1','H2','H3','H4','H5','H6','HEADER','HR','I','IMG','LI','MARK','OL','P','PRE','S','SECTION','SMALL','SPAN','STRONG','SUB','SUMMARY','SUP','TABLE','TBODY','TD','TH','THEAD','TR','U','UL','WBR']);
  const forbiddenTags = new Set(['SCRIPT','STYLE','IFRAME','OBJECT','EMBED','FORM','INPUT','BUTTON','LINK','META','BASE','SVG','MATH','TEMPLATE']);
  function manuscriptFragment(html) {
    const parsed = new DOMParser().parseFromString(String(html ?? ''), 'text/html');
    const result = document.createDocumentFragment();
    function copy(source, parent) {
      if (source.nodeType === Node.TEXT_NODE) { parent.append(document.createTextNode(source.textContent)); return; }
      if (source.nodeType !== Node.ELEMENT_NODE || forbiddenTags.has(source.tagName)) return;
      if (!allowedTags.has(source.tagName)) { source.childNodes.forEach((child) => copy(child, parent)); return; }
      const target = document.createElement(source.tagName.toLowerCase());
      for (const attribute of source.attributes) {
        const key = attribute.name.toLowerCase();
        if (['id','class','title','lang','dir','role','aria-label','aria-labelledby','colspan','rowspan','start','value'].includes(key) || /^data-[a-z0-9-]+$/.test(key)) {
          target.setAttribute(key, attribute.value);
        } else if (key === 'href' && source.tagName === 'A') {
          if (attribute.value.startsWith('#')) target.setAttribute('href', attribute.value);
          else {
            const url = safeUrl(attribute.value);
            if (url) { target.href = url.href; if (url.origin !== location.origin) { target.target = '_blank'; target.rel = 'noopener noreferrer'; } }
          }
        } else if (source.tagName === 'IMG' && ['alt','width','height'].includes(key)) {
          target.setAttribute(key, attribute.value);
        } else if (source.tagName === 'IMG' && key === 'src') {
          const url = safeUrl(attribute.value, true);
          if (url) { target.src = url.href; target.loading = 'lazy'; }
        }
      }
      source.childNodes.forEach((child) => copy(child, target));
      parent.append(target);
    }
    parsed.body.childNodes.forEach((child) => copy(child, result));
    return result;
  }

  function renderMath(element) {
    if (typeof window.renderMathInElement !== 'function') return;
    window.renderMathInElement(element, {
      delimiters: [
        { left: '$$', right: '$$', display: true },
        { left: '\\[', right: '\\]', display: true },
        { left: '\\(', right: '\\)', display: false },
        { left: '$', right: '$', display: false },
      ],
      throwOnError: false, strict: 'ignore', trust: false,
      ignoredTags: ['script','noscript','style','textarea','pre','code','option'],
      errorCallback: () => {},
    });
  }

  async function getJson(path) {
    const response = await fetch(path, { cache: 'no-cache', credentials: 'same-origin' });
    if (!response.ok) throw new Error(`The file could not be loaded (${response.status}).`);
    return response.json();
  }
  function unavailable(container, message, retry) {
    container.replaceChildren();
    const box = node('div', 'error-message');
    box.append(node('p', '', message));
    if (retry) box.append(action('Try again', 'text-button', retry));
    container.append(box);
  }
  function toast(message) {
    $('toast').textContent = message;
    $('toast').hidden = false;
    clearTimeout(state.toastTimer);
    state.toastTimer = setTimeout(() => { $('toast').hidden = true; }, 2600);
  }

  function indexProof(proof) {
    state.proof = proof;
    state.modules = (Array.isArray(proof.modules) ? proof.modules : []).filter((module) => module && module.name && module.path);
    state.modules.sort((a, b) => a.name.localeCompare(b.name));
    for (const module of state.modules) {
      state.byModule.set(module.name, module);
      state.byPath.set(pathOf(module.path), module);
      for (const declaration of Array.isArray(module.declarations) ? module.declarations : []) {
        const item = { ...declaration, module: module.name, path: module.path, sourceUrl: module.sourceUrl };
        item.searchText = `${item.name} ${item.module} ${item.signature || ''}`.toLowerCase();
        state.declarations.push(item);
        if (!state.byDeclaration.has(item.name)) state.byDeclaration.set(item.name, item);
      }
    }
    const repository = safeUrl(proof.repository?.url);
    if (repository) $('repository-link').href = repository.href;
  }

  function renderPaper(paper) {
    state.paper = paper;
    const metadata = paper.metadata || {};
    if (metadata.title) {
      $('paper-title').textContent = metadata.title;
      document.title = metadata.title;
    }
    if (Array.isArray(metadata.authors) && metadata.authors.length) {
      $('paper-authors').replaceChildren();
      metadata.authors.forEach((author, index) => {
        if (index) $('paper-authors').append(node('span', 'author-separator', index === metadata.authors.length - 1 ? '&' : ','));
        $('paper-authors').append(node('span', '', author.name));
      });
      const affiliations = [...new Set(metadata.authors.flatMap((author) => author.affiliations || []))];
      $('paper-affiliations').replaceChildren(...affiliations.map((affiliation) => node('div', '', affiliation)));
    }
    const article = $('paper-article');
    article.replaceChildren();
    if (paper.abstractHtml) {
      const abstract = node('section', 'abstract');
      abstract.id = 'abstract';
      abstract.append(node('h2', 'abstract-heading', 'Abstract'), manuscriptFragment(paper.abstractHtml));
      article.append(abstract);
    }
    for (const section of Array.isArray(paper.sections) ? paper.sections : []) {
      const wrapper = node('section', 'paper-section');
      wrapper.dataset.paperSection = section.id || '';
      wrapper.append(manuscriptFragment(section.html || ''));
      if (section.id && ![...wrapper.querySelectorAll('[id]')].some((el) => el.id === section.id)) wrapper.id = section.id;
      article.append(wrapper);
    }
    if (!article.childNodes.length && paper.articleHtml) article.append(manuscriptFragment(paper.articleHtml));
    decorateSectionNumbers(paper);
    buildPaperSearch(article);
    enhanceStatements(paper);
    renderToc(paper);
    renderMath(article);
    renderMath($('paper-toc'));
    observeSections();
  }

  function decorateSectionNumbers(paper) {
    for (const entry of paper.toc || []) {
      if (entry.level !== 1 || !entry.number) continue;
      const heading = document.getElementById(entry.id);
      if (!heading || !/^H[1-6]$/.test(heading.tagName)) continue;
      const first = heading.firstChild;
      if (first?.nodeType !== Node.TEXT_NODE) continue;
      const prefix = String(entry.number) + '.';
      const text = first.textContent.trimStart();
      if (!text.startsWith(prefix)) continue;
      first.textContent = text.slice(prefix.length).trimStart();
      heading.prepend(node('span', 'section-number', entry.number));
    }
  }

  function renderToc(paper) {
    const toc = $('paper-toc');
    toc.replaceChildren();
    const overview = node('a', 'toc-link', 'Overview');
    overview.href = '#paper';
    overview.dataset.anchor = 'paper';
    toc.append(overview);
    const abstract = node('a', 'toc-link', 'Abstract');
    abstract.href = '#abstract';
    abstract.dataset.anchor = 'abstract';
    toc.append(abstract);
    for (const entry of paper.toc || []) {
      const link = node('a', `toc-link level-${entry.level || 1}`);
      link.href = '#' + encodeURIComponent(entry.id);
      link.dataset.anchor = entry.id;
      if (entry.number) link.append(node('span', 'toc-number', entry.number));
      const title = node('span', 'toc-title');
      title.append(entry.titleHtml ? manuscriptFragment(entry.titleHtml) : document.createTextNode(entry.title || ''));
      link.append(title);
      toc.append(link);
    }
  }

  function enhanceStatements(paper) {
    const anchors = new Map((paper.leanAnchors || []).map((anchor) => [anchor.id, anchor]));
    const roleLabels = {
      proof: 'Proof', component: 'Component', definition: 'Definition',
      specification: 'Statement definition', 'supporting-lemma': 'Supporting lemma',
      'related-formal-component': 'Related component', related: 'Related declaration',
    };
    for (const statement of paper.statements || []) {
      const element = document.getElementById(statement.id);
      if (!element || !$('paper-article').contains(element)) continue;
      const tools = node('footer', 'statement-tools statement-correspondence');
      tools.setAttribute('role', 'group');
      tools.setAttribute('aria-label', `Lean correspondence for ${statement.kind || 'statement'} ${statement.number || ''}`.trim());
      const corresponding = [...new Set(statement.leanAnchorIds || [])].map((id) => anchors.get(id)).filter(Boolean);
      const sharedNotes = [...new Set((Array.isArray(statement.leanNotes) ? statement.leanNotes : []).filter((note) => typeof note === 'string' && note.trim()))];
      if (corresponding.length) {
        const heading = node('div', 'correspondence-heading');
        heading.append(icon('code'), node('span', '', 'Lean correspondence'));
        heading.append(node('span', 'correspondence-count', `${corresponding.length} declaration${corresponding.length === 1 ? '' : 's'}`));
        tools.append(heading);
        const list = node('ul', 'correspondence-list');
        corresponding.forEach((anchor, index) => {
          const qualifiedName = anchor.qualifiedName || anchor.name || anchor.id;
          const item = node('li', 'correspondence-item');
          item.dataset.leanRole = anchor.role || 'declaration';
          const row = node('div', 'correspondence-declaration');
          const role = roleLabels[anchor.role] || (anchor.role ? String(anchor.role).replace(/-/g, ' ') : 'Declaration');
          row.append(node('span', 'correspondence-role', role));
          const button = action('', 'correspondence-source', () => openSource({ ...anchor, path: anchor.file, name: qualifiedName }));
          button.dataset.leanDeclaration = qualifiedName;
          button.append(node('code', '', qualifiedName), node('span', 'correspondence-arrow', '↗'));
          button.title = `Open ${pathOf(anchor.file)} at line ${anchor.line || 1}`;
          button.setAttribute('aria-label', `Open ${qualifiedName} in Lean source, line ${anchor.line || 1}`);
          button.setAttribute('aria-haspopup', 'dialog');
          button.setAttribute('aria-controls', 'source-dialog');
          row.append(button);
          item.append(row);
          const location = pathOf(anchor.file);
          if (location) item.append(node('div', 'correspondence-location', `${location}:${anchor.line || 1}`));
          if (anchor.note && !sharedNotes.includes(anchor.note)) {
            const note = node('p', 'correspondence-note', anchor.note);
            note.id = `lean-note-${statement.id}-${index}`;
            button.setAttribute('aria-describedby', note.id);
            item.append(note);
          }
          list.append(item);
        });
        tools.append(list);
        if (sharedNotes.length) {
          const notes = node('div', 'correspondence-composition');
          for (const note of sharedNotes) notes.append(node('p', 'correspondence-note', note));
          tools.append(notes);
        }
      }
      const used = (statement.uses || []).map((label) => ({ label, entry: paper.labels?.[label] })).filter(({entry}) => entry?.id);
      if (used.length) {
        const uses = node('div', 'statement-uses');
        uses.title = 'Cross-references used in the manuscript';
        uses.append(node('span', 'statement-uses-label', 'Uses'));
        used.forEach(({ label, entry }, index) => {
          if (index) uses.append(document.createTextNode('·'));
          const link = node('a', '', entry.display || entry.number || label);
          link.href = '#' + encodeURIComponent(entry.id);
          link.title = label;
          uses.append(link);
        });
        tools.append(uses);
      }
      if (tools.childNodes.length) {
        element.append(tools);
      }
    }
  }

  function buildPaperSearch(article) {
    const corpus = [];
    for (const element of article.querySelectorAll('h2[id], h3[id], h4[id], p[id], li[id], .equation-row[id]')) {
      const text = cleanText(element.textContent);
      if (text.length < 8) continue;
      const section = element.closest('[data-paper-section]');
      const statement = element.closest('.paper-statement');
      const context = statement?.querySelector('.statement-title')?.textContent || section?.querySelector('h2')?.textContent || 'Abstract';
      corpus.push({ id: element.id, text, lower: text.toLowerCase(), title: cleanText(context), heading: /^H/.test(element.tagName) });
    }
    state.paperSearch = corpus;
  }

  function observeSections() {
    state.observer?.disconnect();
    if (!('IntersectionObserver' in window)) return;
    const targets = [$('abstract'), ...(state.paper?.toc || []).map((entry) => document.getElementById(entry.id))].filter(Boolean);
    state.observer = new IntersectionObserver((entries) => {
      if (state.view !== 'paper' || state.tocNavigation) return;
      const visible = entries.filter((entry) => entry.isIntersecting && entry.time >= state.tocSettledAt).sort((a, b) => a.boundingClientRect.top - b.boundingClientRect.top);
      if (visible.length) setActiveToc(visible[0].target.id);
    }, { rootMargin: '-90px 0px -65% 0px', threshold: 0 });
    targets.forEach((target) => state.observer.observe(target));
  }

  function setActiveToc(id) {
    if (id && ![...$('paper-toc').querySelectorAll('.toc-link')].some((link) => link.dataset.anchor === id)) {
      id = document.getElementById(id)?.closest('[data-paper-section]')?.dataset.paperSection || id;
    }
    for (const link of $('paper-toc').querySelectorAll('.toc-link')) {
      const active = link.dataset.anchor === id;
      link.classList.toggle('is-active', active);
      if (active) link.setAttribute('aria-current', 'location');
      else link.removeAttribute('aria-current');
    }
  }

  function scrollPaperTo(id, scroll) {
    state.tocNavigation?.cancel();
    let idleTimer;
    const cancel = () => {
      clearTimeout(idleTimer);
      window.removeEventListener('scroll', schedule);
      window.removeEventListener('scrollend', settle);
      if (state.tocNavigation?.cancel === cancel) state.tocNavigation = null;
    };
    const settle = () => {
      if (state.tocNavigation?.cancel !== cancel) return;
      setActiveToc(id);
      state.tocSettledAt = performance.now();
      cancel();
    };
    const schedule = () => {
      clearTimeout(idleTimer);
      idleTimer = setTimeout(settle, 180);
    };
    state.tocNavigation = { cancel };
    setActiveToc(id);
    window.addEventListener('scroll', schedule, { passive: true });
    window.addEventListener('scrollend', settle, { once: true });
    scroll();
    schedule();
  }

  function activateView(view, options = {}) {
    const previous = state.view;
    if (!['paper','lean','verification'].includes(view)) view = 'paper';
    if (previous === 'paper' && view !== 'paper') state.paperScroll = window.scrollY;
    state.view = view;
    for (const key of ['paper','lean','verification']) $('view-' + key).hidden = key !== view;
    for (const tab of document.querySelectorAll('.view-tab')) {
      const active = tab.dataset.view === view;
      tab.classList.toggle('is-active', active);
      if (active) tab.setAttribute('aria-current', 'page'); else tab.removeAttribute('aria-current');
    }
    if (view !== 'paper') { state.tocNavigation?.cancel(); setActiveToc(''); }
    closeContents();
    if (options.scroll !== false && previous !== view) window.scrollTo({ top: view === 'paper' ? state.paperScroll : 0, behavior: 'instant' });
  }

  function handleRoute() {
    let hash;
    try { hash = decodeURIComponent(location.hash.slice(1)); } catch { hash = location.hash.slice(1); }
    if (hash === 'main-content') { $('main-content').focus(); return; }
    if (hash === 'verification') { activateView('verification'); return; }
    if (hash === 'lean' || hash.startsWith('lean/module/')) {
      activateView('lean');
      const name = hash.startsWith('lean/module/') ? hash.slice(12) : '';
      if (state.selectedModule !== name && (!name || state.byModule.has(name))) {
        state.selectedModule = name;
        state.declarationLimit = 60;
        renderExplorer();
      }
      return;
    }
    activateView('paper', { scroll: false });
    const id = !hash || hash === 'paper' ? 'paper' : hash;
    requestAnimationFrame(() => {
      if (id === 'paper') { scrollPaperTo('paper', () => window.scrollTo({ top: 0, behavior: 'smooth' })); return; }
      const target = document.getElementById(id);
      if (target && $('view-paper').contains(target)) {
        scrollPaperTo(id, () => target.scrollIntoView({ block: 'start', behavior: 'smooth' }));
        target.classList.remove('anchor-flash');
        requestAnimationFrame(() => target.classList.add('anchor-flash'));
        setTimeout(() => target.classList.remove('anchor-flash'), 1900);
      }
    });
  }

  function renderExplorer() {
    if (!state.proof) return;
    const stats = state.proof.stats || {};
    $('lean-summary').textContent = `${number(state.modules.length)} modules · ${number(state.declarations.length)} named declarations${stats.leanVersion ? ' · Lean ' + String(stats.leanVersion).replace(/^Lean\s*/i, '') : ''}`;
    const query = $('lean-search').value.trim().toLowerCase();
    const kind = $('lean-kind').value;
    renderModuleList(query);
    renderModuleDetail();
    const filtered = state.declarations.filter((declaration) =>
      (!state.selectedModule || declaration.module === state.selectedModule) &&
      (!kind || declaration.kind === kind) && (!query || declaration.searchText.includes(query)));
    const shown = filtered.slice(0, state.declarationLimit);
    $('declaration-count').textContent = filtered.length ? `Showing ${number(shown.length)} of ${number(filtered.length)} declarations` : 'No matching declarations';
    const fragment = document.createDocumentFragment();
    for (const declaration of shown) {
      const row = node('div', 'declaration-row');
      const head = node('div', 'declaration-row-head');
      head.append(node('span', 'declaration-kind', declaration.kind || 'decl'));
      const label = declaration.name.replace(/^GinibreProducts\./, '');
      head.append(action(label, 'declaration-name-button', () => openSource(declaration)));
      row.append(head);
      if (declaration.signature) row.append(node('pre', 'declaration-signature', declaration.signature));
      const location = node('div', 'declaration-location');
      location.append(node('span', '', shortModule(declaration.module)));
      location.append(action('line ' + (declaration.line || 1) + ' ↗', 'text-button', () => openSource(declaration)));
      row.append(location);
      fragment.append(row);
    }
    if (!shown.length) fragment.append(node('p', 'empty-state', 'Try a shorter search, another declaration kind, or a different module.'));
    $('declaration-list').replaceChildren(fragment);
    $('load-declarations').hidden = shown.length >= filtered.length;
    $('clear-module').hidden = !state.selectedModule;
  }

  function renderModuleList(query) {
    const focusedModule = $('module-list').contains(document.activeElement) ? document.activeElement.dataset.module : null;
    const matches = state.modules.filter((module) => !query || module.name.toLowerCase().includes(query) || (module.declarations || []).some((declaration) => `${declaration.name} ${declaration.signature || ''}`.toLowerCase().includes(query)));
    const fragment = document.createDocumentFragment();
    const all = action('All modules', 'module-button' + (!state.selectedModule ? ' is-active' : ''), () => selectModule(''));
    all.dataset.module = '';
    all.setAttribute('aria-pressed', String(!state.selectedModule));
    all.setAttribute('aria-controls', 'declaration-list');
    fragment.append(all);
    for (const module of matches) {
      const button = action(shortModule(module.name), 'module-button' + (state.selectedModule === module.name ? ' is-active' : ''), () => selectModule(module.name));
      button.title = module.name;
      button.dataset.module = module.name;
      button.setAttribute('aria-pressed', String(state.selectedModule === module.name));
      button.setAttribute('aria-controls', 'declaration-list');
      fragment.append(button);
    }
    if (!matches.length) fragment.append(node('p', 'empty-state', 'No matching modules.'));
    $('module-list').replaceChildren(fragment);
    if (focusedModule !== null && focusedModule !== undefined) {
      [...$('module-list').querySelectorAll('button')].find((button) => button.dataset.module === focusedModule)?.focus({ preventScroll: true });
    }
  }

  function selectModule(name) {
    state.selectedModule = name;
    state.declarationLimit = 60;
    renderExplorer();
    const hash = name ? '#lean/module/' + encodeURIComponent(name) : '#lean';
    if (location.hash === hash) activateView('lean'); else location.hash = hash;
  }

  function renderModuleDetail() {
    const host = $('module-detail');
    host.replaceChildren();
    const module = state.byModule.get(state.selectedModule);
    if (!module) return;
    const box = node('section', 'module-detail');
    box.append(node('h2', '', shortModule(module.name)));
    const path = node('div', 'module-file');
    path.append(node('span', '', pathOf(module.path)), action('Read source ↗', 'text-button', () => openSource(module)));
    box.append(path);
    function imports(label, modules) {
      if (!modules.length) return;
      box.append(node('h3', 'imports-heading', label));
      const list = node('div', 'import-list');
      for (const name of modules) {
        const item = state.byModule.has(name) ? action(shortModule(name), 'import-link', () => selectModule(name)) : node('span', 'import-link', shortModule(name));
        item.title = name;
        list.append(item);
      }
      box.append(list);
    }
    imports('Local module imports', module.imports || []);
    imports('Imported by', state.modules.filter((other) => (other.imports || []).includes(module.name)).map((other) => other.name));
    host.append(box);
  }

  function renderMainDeclarations() {
    const host = $('main-declarations');
    host.replaceChildren();
    for (const declaration of state.proof?.mainDeclarations || []) {
      const row = node('div', 'main-declaration');
      const body = node('div');
      body.append(action(declaration.name, 'declaration-name-button', () => openSource(declaration)));
      if (declaration.title) body.append(node('p', '', declaration.title));
      row.append(body, action('Read source ↗', 'text-button', () => openSource(declaration)));
      host.append(row);
    }
    const kinds = [...new Set(state.declarations.map((declaration) => declaration.kind).filter(Boolean))].sort();
    $('lean-kind').replaceChildren(node('option', '', 'All declarations'));
    $('lean-kind').firstChild.value = '';
    for (const kind of kinds) { const option = node('option', '', kind); option.value = kind; $('lean-kind').append(option); }
  }

  function yesNo(value) { return value === true ? 'Yes' : value === false ? 'No' : 'Not recorded'; }
  function utcDate(value) {
    if (!value) return 'Not recorded';
    const date = new Date(value);
    if (!Number.isFinite(date.getTime())) return 'Not recorded';
    return new Intl.DateTimeFormat('en', { dateStyle: 'medium', timeStyle: 'short', timeZone: 'UTC' }).format(date) + ' UTC';
  }
  function renderVerification(record) {
    state.verification = record;
    const verified = record.status === 'verified' && record.sourceClosureFreshlyBuilt === true;
    const host = $('verification-content');
    host.replaceChildren();
    const status = node('div', 'verification-status ' + (verified ? 'verified' : 'pending'));
    const symbol = node('span', 'verification-symbol');
    symbol.append(icon(verified ? 'check' : 'clock'));
    const description = node('div');
    description.append(node('h2', '', verified ? 'Build verified' : 'Final verification pending'));
    const currentIndex = state.modules.length ? `The current source index contains ${number(state.modules.length)} modules. ` : '';
    description.append(node('p', '', verified ? 'The published verification record reports a successful check of the current source closure.' : currentIndex + 'Fresh verification is pending. The build counts and check date below belong to a prior record.'));
    status.append(symbol, description);
    host.append(status);
    const table = node('dl', 'verification-table');
    const buildLabel = (label) => verified ? label : 'Prior record · ' + label.toLowerCase();
    const rows = [
      [buildLabel('Compiler exit code'), record.compilerExitCode === null || record.compilerExitCode === undefined ? 'Not recorded' : String(record.compilerExitCode)],
      [buildLabel('Modules verified'), Number.isFinite(record.modulesVerified) ? number(record.modulesVerified) : 'Not recorded'],
      [buildLabel('Audited closed targets'), Number.isFinite(record.auditedClosedTargets) ? number(record.auditedClosedTargets) : Array.isArray(record.auditedClosedTargets) ? number(record.auditedClosedTargets.length) : 'Not recorded'],
      [buildLabel('Recorded check'), utcDate(record.checkedUtc)],
      ['Lean version', state.proof?.stats?.leanVersion || 'Not recorded'],
      ['Source closure freshly built', yesNo(record.sourceClosureFreshlyBuilt)],
      ['Mathlib tracked tree clean', yesNo(record.mathlibTrackedTreeClean)],
      ['Mathlib revision', record.mathlibRevision || state.proof?.stats?.mathlibRevision || 'Not recorded'],
    ];
    for (const [label, value] of rows) {
      const dd = node('dd');
      dd.append(node(label === 'Mathlib revision' ? 'code' : 'span', '', value));
      table.append(node('dt', '', label), dd);
    }
    host.append(table, node('h2', 'verification-heading', 'Main declarations'));
    const targets = node('ul', 'target-list');
    for (const target of state.proof?.mainDeclarations || []) {
      const item = node('li');
      item.append(action(target.name, 'declaration-name-button', () => openSource(target)));
      if (target.title) item.append(node('span', 'target-detail', target.title));
      targets.append(item);
    }
    host.append(targets);
    host.append(node('h2', 'verification-heading', 'Permitted axioms'));
    const axioms = node('div', 'axiom-list');
    const permitted = Array.isArray(record.permittedAxioms) ? record.permittedAxioms : [];
    for (const axiom of permitted) axioms.append(node('code', '', typeof axiom === 'string' ? axiom : axiom.name || ''));
    if (!permitted.length) axioms.append(node('span', 'target-detail', 'No axiom list was recorded.'));
    host.append(axioms);
    host.append(node('p', 'verification-note', 'Lean links in the paper open indexed source declarations. The build record identifies the checked targets; “Uses” links record cross-references in the manuscript. Module imports in the explorer come directly from the source index.'));
    const downloads = node('div', 'verification-downloads');
    const availableDownloads = [['Manuscript source', 'downloads/product-RMT.tex']];
    if (verified) availableDownloads.unshift(['Download certificate', record.certificateUrl], ['Read build log', record.buildLogUrl]);
    for (const [label, url] of availableDownloads) {
      const safe = safeUrl(url, true);
      if (!safe) continue;
      const link = node('a', '', label + ' ↗');
      link.href = safe.href;
      link.target = '_blank';
      link.rel = 'noopener';
      downloads.append(link);
    }
    host.append(downloads);
    $('sidebar-status').textContent = verified ? 'Build verified' : 'Verification pending';
    $('sidebar-verification').querySelector('.status-dot').className = 'status-dot ' + (verified ? 'verified' : 'pending');
  }

  function repositorySource(path, line) {
    const base = safeUrl(state.proof?.repository?.url || $('repository-link').href);
    if (!base || !path) return null;
    const branch = state.proof?.repository?.branch || 'main';
    const url = new URL(base.href.replace(/\/$/, '') + '/blob/' + encodeURIComponent(branch) + '/' + path.split('/').map(encodeURIComponent).join('/'));
    if (line) url.hash = 'L' + line;
    return url.href;
  }
  function resolveSource(target) {
    const declaration = state.byDeclaration.get(target.qualifiedName || target.name);
    const path = pathOf(target.path || target.file || declaration?.path || '');
    const module = state.byPath.get(path) || state.byModule.get(target.module || target.name);
    const line = Math.max(1, Math.floor(Number(target.line || declaration?.line || 1)));
    return { path: path || pathOf(module?.path), line: Number.isFinite(line) ? line : 1,
      name: target.qualifiedName || target.name || module?.name || path,
      url: module?.sourceUrl || target.sourceUrl || (path.startsWith('GinibreProducts/') ? 'sources/' + path : null),
      sha256: module?.sha256 || target.sourceSha256 || null };
  }

  async function openSource(target) {
    const source = resolveSource(target);
    const request = ++state.sourceRequest;
    state.sourceText = '';
    $('copy-source').disabled = true;
    $('source-title').textContent = source.name || 'Source file';
    $('source-path').textContent = source.path;
    $('source-location').textContent = 'Line ' + number(source.line);
    $('source-status').textContent = 'Loading the original source file…';
    $('source-code').replaceChildren(node('div', 'paper-loading', 'Loading source…'));
    const github = repositorySource(source.path, source.line);
    $('source-github').hidden = !github;
    if (github) $('source-github').href = github;
    if ($('search-dialog').open) $('search-dialog').close();
    if (!$('source-dialog').open) { state.sourceFocus = document.activeElement; $('source-dialog').showModal(); }
    document.body.classList.add('modal-open');
    const url = safeUrl(source.url, true);
    if (!url) {
      unavailable($('source-code'), 'This declaration has no source file in the published index.');
      $('source-status').textContent = 'No source location is available.';
      return;
    }
    try {
      if (!state.sourceCache.has(url.href)) {
        state.sourceCache.set(url.href, fetch(url.href, { credentials: 'same-origin', cache: 'no-cache' }).then((response) => {
          if (!response.ok) throw new Error('Source unavailable');
          return response.text();
        }).catch((error) => { state.sourceCache.delete(url.href); throw error; }));
      }
      const text = await state.sourceCache.get(url.href);
      if (request !== state.sourceRequest) return;
      state.sourceText = text;
      const lines = text.split(/\r?\n/);
      const fragment = document.createDocumentFragment();
      lines.forEach((line, index) => {
        const row = node('div', 'source-line' + (index + 1 === source.line ? ' is-target' : ''));
        row.dataset.line = String(index + 1);
        const label = node('span', 'line-number', index + 1);
        label.setAttribute('aria-hidden', 'true');
        const code = node('code', 'line-code');
        appendLeanLine(code, line);
        row.append(label, code);
        fragment.append(row);
      });
      $('source-code').replaceChildren(fragment);
      $('source-location').textContent = `Line ${number(Math.min(source.line, lines.length))} of ${number(lines.length)}`;
      $('source-status').textContent = source.sha256 ? 'SHA-256 · ' + source.sha256 : 'Original source · ' + source.path;
      $('copy-source').disabled = false;
      requestAnimationFrame(() => {
        const line = $('source-code').querySelector('.is-target');
        if (line) $('source-code').scrollTop = Math.max(0, line.offsetTop - $('source-code').offsetTop - $('source-code').clientHeight * .32);
        else $('source-code').scrollTop = 0;
      });
    } catch {
      if (request !== state.sourceRequest) return;
      unavailable($('source-code'), 'The source file could not be loaded. Please retry or open its repository location.', () => openSource(target));
      $('source-status').textContent = 'Source file unavailable.';
    }
  }

  function appendLeanLine(code, text) {
    // Lightweight presentation only; every character is retained as text.
    const pattern = /--.*$|"(?:\\.|[^"\\])*"|\b(?:import|namespace|end|open|scoped|section|noncomputable|variable|variables|def|theorem|lemma|structure|inductive|abbrev|instance|where|by|private|protected|class|attribute|set_option|include|omit|example|opaque|axiom)\b/g;
    let cursor = 0;
    for (const match of text.matchAll(pattern)) {
      code.append(document.createTextNode(text.slice(cursor, match.index)));
      const type = match[0].startsWith('--') ? 'source-comment' : match[0].startsWith('"') ? 'source-string' : 'source-keyword';
      code.append(node('span', type, match[0]));
      cursor = match.index + match[0].length;
    }
    code.append(document.createTextNode(text.slice(cursor)));
  }

  function excerpt(text, query, limit = 180) {
    const at = text.toLowerCase().indexOf(query.toLowerCase());
    const start = Math.max(0, at - 55);
    return (start ? '…' : '') + text.slice(start, start + limit) + (text.length > start + limit ? '…' : '');
  }
  function highlighted(text, query) {
    const fragment = document.createDocumentFragment();
    let cursor = 0;
    const lower = text.toLowerCase(), q = query.toLowerCase();
    while (q && cursor < text.length) {
      const at = lower.indexOf(q, cursor);
      if (at < 0) break;
      fragment.append(document.createTextNode(text.slice(cursor, at)), node('mark', '', text.slice(at, at + q.length)));
      cursor = at + q.length;
    }
    fragment.append(document.createTextNode(text.slice(cursor)));
    return fragment;
  }
  function runSearch() {
    const query = $('global-search').value.trim();
    const lower = query.toLowerCase();
    const host = $('search-results');
    host.replaceChildren();
    if (query.length < 2) { host.append(node('p', 'search-hint', query ? 'Enter at least two characters to search.' : 'Search a theorem, a phrase, or a Lean declaration.')); return; }
    const papers = state.paperSearch.filter((item) => item.lower.includes(lower));
    papers.sort((a, b) => Number(b.heading) - Number(a.heading));
    const declarations = state.declarations.filter((item) => item.name.toLowerCase().includes(lower));
    declarations.sort((a, b) => a.name.length - b.name.length);
    const modules = state.modules.filter((item) => item.name.toLowerCase().includes(lower));
    const total = papers.length + declarations.length + modules.length;
    host.append(node('div', 'search-result-count', `${number(total)} result${total === 1 ? '' : 's'}${total > 45 ? ' · showing the first 45' : ''}`));
    let count = 0;
    for (const item of papers.slice(0, 20)) {
      if (count++ >= 45) break;
      const button = action('', 'search-result', () => {
        $('search-dialog').close();
        if (location.hash === '#' + encodeURIComponent(item.id)) handleRoute(); else location.hash = encodeURIComponent(item.id);
      });
      button.append(node('div', 'search-result-label', 'PAPER'));
      const title = node('span', 'search-result-title'); title.append(highlighted(item.title, query));
      const detail = node('span', 'search-result-excerpt'); detail.append(highlighted(excerpt(item.text, query), query));
      button.append(title, detail);
      host.append(button);
    }
    for (const item of declarations) {
      if (count++ >= 42) break;
      const button = action('', 'search-result search-result-code', () => openSource(item));
      button.append(node('div', 'search-result-label', 'LEAN · ' + (item.kind || 'DECLARATION').toUpperCase()));
      const title = node('span', 'search-result-title'); title.append(highlighted(item.name, query));
      button.append(title, node('span', 'search-result-excerpt', pathOf(item.path) + ':' + item.line));
      host.append(button);
    }
    for (const item of modules.slice(0, 3)) {
      if (count++ >= 45) break;
      const button = action('', 'search-result search-result-code', () => { $('search-dialog').close(); selectModule(item.name); });
      button.append(node('div', 'search-result-label', 'MODULE'));
      const title = node('span', 'search-result-title'); title.append(highlighted(item.name, query));
      button.append(title);
      host.append(button);
    }
    if (!total) host.append(node('p', 'search-hint', 'No results. Try a shorter phrase or part of a declaration name.'));
  }

  function openSearch() {
    closeContents();
    if ($('source-dialog').open) $('source-dialog').close();
    if (!$('search-dialog').open) $('search-dialog').showModal();
    document.body.classList.add('modal-open');
    $('global-search').focus();
    $('global-search').select();
    runSearch();
  }
  function openContents() {
    $('contents-sidebar').inert = false;
    document.querySelector('.workspace').inert = true;
    document.body.classList.add('contents-open');
    $('sidebar-shade').hidden = false;
    $('open-contents').setAttribute('aria-expanded', 'true');
    $('close-contents').focus();
  }
  function closeContents() {
    document.body.classList.remove('contents-open');
    $('sidebar-shade').hidden = true;
    $('open-contents').setAttribute('aria-expanded', 'false');
    $('contents-sidebar').inert = window.innerWidth <= 950;
    document.querySelector('.workspace').inert = false;
  }

  function bindEvents() {
    $('sidebar-search').addEventListener('click', openSearch);
    $('header-search').addEventListener('click', openSearch);
    $('global-search').addEventListener('input', debounce(runSearch, 110));
    $('global-search').addEventListener('keydown', (event) => {
      if (event.key === 'Enter') { event.preventDefault(); $('search-results').querySelector('button')?.click(); }
      if (event.key === 'ArrowDown') { event.preventDefault(); $('search-results').querySelector('button')?.focus(); }
    });
    $('search-results').addEventListener('keydown', (event) => {
      if (!['ArrowDown','ArrowUp'].includes(event.key)) return;
      const items = [...$('search-results').querySelectorAll('button')];
      const index = items.indexOf(document.activeElement);
      event.preventDefault();
      if (event.key === 'ArrowUp' && index <= 0) $('global-search').focus();
      else items[Math.max(0, Math.min(items.length - 1, index + (event.key === 'ArrowDown' ? 1 : -1)))]?.focus();
    });
    $('lean-search').addEventListener('input', debounce(() => { state.declarationLimit = 60; renderExplorer(); }));
    $('lean-kind').addEventListener('change', () => { state.declarationLimit = 60; renderExplorer(); });
    $('clear-module').addEventListener('click', () => selectModule(''));
    $('load-declarations').addEventListener('click', () => { state.declarationLimit += 80; renderExplorer(); });
    $('open-contents').addEventListener('click', openContents);
    $('close-contents').addEventListener('click', closeContents);
    $('sidebar-shade').addEventListener('click', closeContents);
    $('close-source').addEventListener('click', () => $('source-dialog').close());
    $('copy-source').addEventListener('click', async () => {
      try { await navigator.clipboard.writeText(state.sourceText); toast('Source copied'); }
      catch { toast('Copy is unavailable in this browser. You can select the source text.'); }
    });
    $('print-paper').addEventListener('click', () => {
      activateView('paper', { scroll: false });
      setTimeout(() => window.print(), 100);
    });
    for (const dialog of [$('search-dialog'), $('source-dialog')]) {
      dialog.addEventListener('click', (event) => {
        if (event.target !== dialog) return;
        const rect = dialog.getBoundingClientRect();
        if (event.clientX < rect.left || event.clientX > rect.right || event.clientY < rect.top || event.clientY > rect.bottom) dialog.close();
      });
      dialog.addEventListener('close', () => {
        if (!$('search-dialog').open && !$('source-dialog').open) document.body.classList.remove('modal-open');
        if (dialog === $('source-dialog')) { ++state.sourceRequest; state.sourceFocus?.focus({ preventScroll: true }); }
      });
    }
    document.addEventListener('keydown', (event) => {
      const editing = /^(INPUT|TEXTAREA|SELECT)$/.test(document.activeElement?.tagName || '') || document.activeElement?.isContentEditable;
      if ((event.key === 'k' && (event.ctrlKey || event.metaKey)) || (event.key === '/' && !editing && !$('source-dialog').open)) { event.preventDefault(); openSearch(); }
      if (event.key === 'Escape' && document.body.classList.contains('contents-open')) { closeContents(); $('open-contents').focus(); }
      if (event.key === 'Tab' && document.body.classList.contains('contents-open')) {
        const items = [...$('contents-sidebar').querySelectorAll('a[href],button')].filter((el) => !el.hidden && el.getClientRects().length);
        const first = items[0], last = items[items.length - 1];
        if (event.shiftKey && document.activeElement === first) { event.preventDefault(); last?.focus(); }
        else if (!event.shiftKey && document.activeElement === last) { event.preventDefault(); first?.focus(); }
      }
    });
    document.addEventListener('click', (event) => {
      const link = event.target.closest('a[href^="#"]');
      if (!link) return;
      closeContents();
      if (link.getAttribute('href') === location.hash) handleRoute();
    });
    window.addEventListener('hashchange', handleRoute);
    window.addEventListener('scroll', () => { if (state.view === 'paper' && !state.tocNavigation && window.scrollY < 90) setActiveToc('paper'); }, { passive: true });
    window.addEventListener('resize', () => { if (window.innerWidth > 950 || !document.body.classList.contains('contents-open')) closeContents(); }, { passive: true });
    closeContents();
  }

  async function start() {
    bindEvents();
    const results = await Promise.allSettled([getJson('paper.json'), getJson('proof-data.json'), getJson('verification.json')]);
    if (results[1].status === 'fulfilled') { indexProof(results[1].value); renderMainDeclarations(); renderExplorer(); }
    else { $('lean-summary').textContent = 'Source index unavailable'; unavailable($('declaration-list'), 'The source index could not be loaded.', () => location.reload()); }
    if (results[0].status === 'fulfilled') renderPaper(results[0].value);
    else unavailable($('paper-article'), 'The manuscript could not be loaded. The PDF and manuscript download remain available above.', () => location.reload());
    if (results[2].status === 'fulfilled') renderVerification(results[2].value);
    else { unavailable($('verification-content'), 'The verification record could not be loaded.', () => location.reload()); $('sidebar-status').textContent = 'Record unavailable'; }
    handleRoute();
  }
  start().catch(() => {
    unavailable($('paper-article'), 'The reader could not be initialized. Please reload the page, or open the PDF above.', () => location.reload());
  });
})();

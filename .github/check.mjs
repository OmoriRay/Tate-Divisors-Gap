import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { readFileSync, readdirSync, statSync } from 'node:fs';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';

process.chdir(fileURLToPath(new URL('../', import.meta.url)));
const version = '4.0.0';
const date = '2026-12-29';
const title = 'Extremal divisor-product indices, additive transfers and density phase transitions';
const author = 'omoriray';
const read = path => readFileSync(path, 'utf8');
function inspect(path) {
  if (statSync(path).isDirectory()) {
    for (const name of readdirSync(path)) inspect(join(path, name));
    return;
  }
  if (path.toLowerCase().endsWith('.pdf')) return;
  const bytes = readFileSync(path);
  const bad = bytes.findIndex(b => b > 127 || b === 0);
  assert.equal(bad, -1, path + ' invalid text byte at ' + bad);
}
for (const path of ['.gitignore', 'paper', 'scripts', 'README.md', 'CITATION.cff', '.zenodo.json', '.github']) {
  inspect(path);
}

const main = read('paper/main.tex');
const submission = read('paper/tlms-submission.tex');
const cff = read('CITATION.cff');
const metadata = JSON.parse(read('.zenodo.json'));
const readme = read('README.md');
const ci = read('.github/workflows/ci.yml');
assert.ok(main === submission, 'The two TeX editions must be byte-identical');
for (const source of [main, cff, read('.zenodo.json'), readme, ci]) {
  assert.doesNotMatch(source, /\bdraft\w*|\bpending\b|to be confirmed|co[- ]?author|project attribution/i);
}
assert.deepEqual(main.match(/\\author(?:\[[^\]]*\])?\s*\{[^}]*\}/g), ['\\author{omoriray}']);
assert.deepEqual(main.match(/pdfauthor\s*=\s*\{[^}]*\}/g), ['pdfauthor={omoriray}']);
assert.ok(main.includes('\\date{December 29, 2026 (v' + version + ')}'));
assert.ok(main.includes('pdftitle={' + metadata.title + '}'));
assert.match(main, /\\usepackage\[[^\]]*\bhypertexnames=false\b[^\]]*\]\{hyperref\}/);
assert.ok(main.includes('\\tableofcontents'));
assert.ok(main.includes('\\subsection{Methodology and AI Assistance Disclosure}'));
const disclosure = /% BEGIN_DISCLOSURE[\s\S]*?% END_DISCLOSURE/;
assert.match(main.match(disclosure)[0], /omoriray directed the project and is solely responsible/);
assert.doesNotMatch(main.replace(disclosure, ''), /OpenAI|Gemini|\\setcounter\{theorem\}|\.github[\\/]|check\.mjs/);
assert.ok(main.includes('scripts/verify\\_certificates.py'));
assert.deepEqual(keys(main, /\\begin\{theorem\}\[[^\]]+\]\\label\{th:([A-Z])\}/g), [...'ABC']);
assert.equal(main.match(/\\begin\{theorem\}/g).length, 3);
assert.equal(main.match(/\\section\{/g).length, 8);
assert.doesNotMatch(readdirSync('paper').join('\n'), /fonts\.conf|\.cache-\d+|\.(?:aux|toc|out|log|xdv)$/m);
assert.ok(read('scripts/verify_certificates.py').includes('v' + version + ' (' + date + ')'));

function keys(source, pattern) {
  return [...source.matchAll(pattern)].flatMap(m => m[1].split(',').map(x => x.trim()));
}
function checkReferences(source) {
  const tex = source.replace(/(?<!\\)%.*$/gm, '');
  const labels = keys(tex, /\\label\{([^}]+)\}/g);
  const bib = keys(tex, /\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}/g);
  const cites = keys(tex, /\\cite(?:\[[^\]]*\])?\{([^}]+)\}/g);
  const refs = keys(tex, /\\(?:eqref|ref|pageref|autoref|cref|Cref)\*?\{([^}]+)\}/g);
  assert.equal(new Set(labels).size, labels.length, 'Duplicate label');
  assert.equal(new Set(bib).size, bib.length, 'Duplicate bibliography key');
  assert.deepEqual(bib, ['Fulton', 'Karpenko', 'Unitary', 'KM', 'Milne']);
  for (const key of labels) assert.ok(refs.includes(key), 'Unused label ' + key);
  for (const key of refs) assert.ok(labels.includes(key), 'Unresolved reference ' + key);
  for (const key of cites) assert.ok(bib.includes(key), 'Unresolved citation ' + key);
  for (const key of bib) assert.ok(cites.includes(key), 'Uncited entry ' + key);
}
checkReferences(main);
assert.equal(metadata.title, title);
assert.equal(main.match(/\\title\[[^\]]+\]\{([^}]+)\}/)[1].replace(/\\\\\s*/g, ' '), title);
assert.equal(metadata.version, version);
assert.deepEqual(keys(cff, /^  - "([^"]+)"$/gm), metadata.keywords);
assert.ok(read('.gitignore').includes('v' + version + ' | ' + date));
assert.ok(ci.includes('node .github/check.mjs'));
assert.ok(main.includes('\\cite[\\S3]{Unitary}') && main.includes('\\cite[Remark 4.2]{KM}'));
assert.match(main, /\\bibitem\{Unitary\}[^]*?arXiv:1204\.0379[^]*?\\bibitem\{KM\}/);
assert.deepEqual(keys(main, /\\label\{th:([^}]+)\}/g), [...'ABC']);
assert.equal(metadata.publication_date, date);
assert.deepEqual(metadata.creators, [{ name: author }]);
assert.ok(cff.includes('version: "' + version + '"') && cff.includes('date-released: "' + date + '"'));
assert.deepEqual([...cff.matchAll(/^\s*title: "(.+)"$/gm)].map(m => m[1]), [metadata.title, metadata.title]);
assert.deepEqual(keys(cff, /^\s*- name: (.+)$/gm), ['"omoriray"', '"omoriray"']);
assert.doesNotMatch(cff, /OpenAI|Gemini/);
assert.ok(cff.includes('notes: "Preprint v' + version + ', December 29, 2026."'));
assert.ok(metadata.description.startsWith(cff.match(/^abstract: "(.+)"$/m)[1]));
assert.ok(readme.split(/\r?\n/)[0] === '# ' + metadata.title);
assert.match(readme, /^\*\*Sole responsible author\*\* omoriray\r?$/m);
assert.doesNotMatch(readme.split('**Methodology and AI Assistance Disclosure**')[0], /OpenAI|Gemini/);
for (const script of ['verify_certificates', 'check_pdfs']) {
  assert.ok(readme.includes('python -B scripts/' + script + '.py'));
}
assert.ok(main.includes('Tightest slacks') && main.includes('15\\,266'));
assert.ok(readme.includes('15,266') && readme.includes('145 closed'));
for (const token of ['M_d^{\\mathrm{cyc}}=2^{A_d}', '0.49612991428408881179',
                     '0.49612991428408881180', "M'_d=2^{A_d+B_d^*}", '24309', '537824', '972d^2']) {
  for (const source of [main, readme]) assert.ok(source.includes(token), 'Missing result ' + token);
}
for (const token of ['degree six', 'cyclic', 'finite field', 'Weil restrictions']) {
  for (const source of [readme, metadata.description]) assert.ok(source.includes(token), 'Missing ' + token);
}
for (const source of [readme, ci]) {
  for (const token of ['v' + version, date, author]) assert.ok(source.includes(token), 'Missing ' + token);
}
for (const letter of 'ABC') {
  for (const source of [readme, metadata.description]) assert.ok(source.includes('Theorem ' + letter));
}
execFileSync('python', ['-B', 'scripts/check_pdfs.py'], { stdio: 'inherit' });
execFileSync('python', ['-B', 'scripts/verify_certificates.py'], { stdio: 'inherit' });
console.log('PASS v4.0.0 ASCII, sole author, identical editions, Theorems A-C, citations, PDFs, logs and metadata');

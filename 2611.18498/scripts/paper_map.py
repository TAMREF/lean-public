#!/usr/bin/env python3
"""Check pinned paper labels and Lean names; generate the correspondence view.

This checks references and signatures, not mathematical equivalence of prose
and Lean. The manually reviewed scope notes remain part of the mapping.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--paper', type=Path, default=ROOT.parents[1] / 'atsp-common-guarantee')
parser.add_argument('--write', action='store_true', help='regenerate docs/paper-map.md')
args = parser.parse_args()
data = json.loads((ROOT / 'docs/paper-map.json').read_text())

texts = {}
for name, expected in data['source_hashes'].items():
    path = args.paper / name
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise SystemExit(f'Paper changed: {name}; review the mapping before repinning it.')
    texts[name] = path.read_text()

labels = {}
for file, text in texts.items():
    for match in re.finditer(r'\\label\{([^}]+)\}', text):
        label = match.group(1)
        if label in labels:
            raise SystemExit(f'Duplicate paper label: {label}')
        labels[label] = (file, text.count('\n', 0, match.start()) + 1)

# Resolve theorem numbers from the actual main document's section order.
numbers, titles = {}, {}
section = 0
appendix = False
for token in re.finditer(r'\\appendix|\\input\{([^}]+)\}', texts['main.tex']):
    if token.group(0) == '\\appendix':
        appendix, section = True, 0
        continue
    file = token.group(1) + '.tex'
    if not file.startswith('sections/'):
        continue
    section += 1
    prefix = chr(ord('A') + section - 1) if appendix else str(section)
    count = 0
    for env in re.finditer(r'\\begin\{(theorem|lemma|proposition|corollary|remark)\}(.*?)\\end\{\1\}', texts[file], re.S):
        count += 1
        body = env.group(2)
        title = re.match(r'\[(.*?)\]\s*(?:\\label|\n)', body, re.S)
        title = re.sub(r'\s*\{?\\cite(?:\[[^\]]*\])?\{[^}]*\}\}?', '', title.group(1)).strip() if title else ''
        lab = re.search(r'\\label\{([^}]+)\}', body)
        key = lab.group(1) if lab else title
        numbers[key], titles[key] = f'{prefix}.{count}', title
        labels.setdefault(key, (file, texts[file].count('\n', 0, env.start()) + 1))

mapped = {row['label'] for row in data['entries']}
required = {label for label in labels if label.startswith(('thm:', 'lem:', 'prop:', 'cor:'))}
if required - mapped:
    raise SystemExit(f'Unmapped paper statements: {sorted(required - mapped)}')
if len(mapped) != len(data['entries']):
    raise SystemExit('Duplicate mapping entry')

def locate(ref):
    text = (ROOT / ref['file']).read_text()
    # Qualified names are resolved by Lean below. Here locate their source declaration.
    declarations = list(re.finditer(r'^(?:private\s+)?(?:noncomputable\s+)?(?:theorem|def|structure|abbrev)\s+(?P<decl>[\w.]+)(?=[\s:{(])', text, re.M))
    matches = [m for m in declarations if ref['name'] == m['decl'] or ref['name'].endswith('.' + m['decl'])]
    if matches:
        specificity = max(m['decl'].count('.') for m in matches)
        matches = [m for m in matches if m['decl'].count('.') == specificity]
    if len(matches) != 1:
        raise SystemExit(f'Cannot uniquely locate {ref["name"]} in {ref["file"]}')
    return text.count('\n', 0, matches[0].start()) + 1

refs = [ref for row in data['entries'] for ref in row['lean']] + data['external_inputs']
locations = {(ref['file'], ref['name']): locate(ref) for ref in refs}

# Elaborate every mapped name against the built project. A textual hit alone
# does not validate a namespace, theorem availability, or import closure.
names = sorted({ref['name'] for ref in refs})
with tempfile.TemporaryDirectory(prefix='atsp-paper-map-') as tmp:
    check = Path(tmp) / 'Check.lean'
    check.write_text('import ATSP\n' + '\n'.join(f'#check {name}' for name in names) + '\n' +
                     '\n'.join(f'#print axioms {name}' for name in data['audited_theorems']) + '\n')
    result = subprocess.run(['lake', 'env', 'lean', str(check)], cwd=ROOT, text=True, capture_output=True)
    if result.returncode:
        errors = [line for line in result.stdout.splitlines() if 'error' in line]
        raise SystemExit('\n'.join(errors) + '\n' + result.stderr)
    if 'sorryAx' in result.stdout:
        raise SystemExit('A checked public theorem depends on sorryAx')

def link(ref):
    line = locations[(ref['file'], ref['name'])]
    return f'[`{ref["name"]}`](../{ref["file"]}#L{line})'

lines = [
    '# Statement map', '',
    f'Every numbered statement of [{data["paper_title"]}]({data["paper_url"]}), version {data["paper_version"]}, and its '
    'Lean counterpart. The statuses are defined in [the main README](../../README.md#what-the-statuses-mean). Running time and output size '
    'are out of scope for every row: Lean proves that an output with the stated cost exists.', '',
    'This page is generated from `paper-map.json` by `scripts/paper_map.py`. Places such as `sections/cover.tex:56` '
    f'refer to the LaTeX source of 13 November 2026 (revision `{data["paper_revision"][:7]}`), the day version 1 was posted.', '',
    '| Statement | Status | Lean | Note |',
    '| --- | --- | --- | --- |',
]
for row in data['entries']:
    label = row['label']
    if label not in labels:
        raise SystemExit(f'Unknown paper label: {label}')
    file, line = labels[label]
    title = row.get('title') or titles.get(label, '')
    head = f'**{numbers[label]}** {title}' if label in numbers else title
    declarations = '<br>'.join(link(ref) for ref in row['lean']) or '—'
    lines.append(f'| {head}<br>`{file}:{line}` | {row["status"]} | {declarations} | {row["note"]} |')

lines += ['', '## Assumed results', '',
          'These named `Prop` interfaces are passed as theorem arguments. '
          'The first five feed recursive augmentation; nice paths, tour reduction, path normalization, '
          'and the classical prior results have distinct downstream uses.', '',
          '[External input contracts](external-inputs.md) describe the source correspondence '
          'and representation assumptions. The classical inputs require balanced regional '
          'connectivity and cost, with a nice-path family chosen before positive dual weights. '
          'Internal support follows from the proved boundary-weight adapter; the source '
          'recursion remains an external assumption.', '',
          '| Lean input | Original result | Required contract |', '| --- | --- | --- |']
for ref in data['external_inputs']:
    lines.append(f'| {link(ref)} | {ref["source"]} | {ref["note"]} |')
lines += ['', 'TV25 numbering is from the [authors’ book](https://www.or.uni-bonn.de/tspbook/book.pdf). '
          'The path normalization input packages TV25 Lemmas 9.9, 9.10 and 9.16. '
          'The standard VP branch needs Lemma 7.13; its Vygen instantiation needs '
          '[Vyg26, Theorem 3](https://arxiv.org/html/2603.14334v1). These results remain explicit inputs.', '',
          '## Parameter and representation correspondence', '',
          '| Paper | Lean representation | Meaning |', '| --- | --- | --- |',
          '| target `ρ` | `2 + Parameters.q` | `Paper.lean` proves the conversion. |',
          '| restart `δ` | second argument `ε` of `mergingCoefficient` | Distinct from approximation slack. |',
          '| approximation `ε` | positive `η` in `manuscript_approximation_near_limit` | Only a binder name differs. |',
          '| `M_W`, `cov_W(B)`, `d_W` | `regionVolume`, `regionCoverage`, maximum `augmentedCost` | `coverage_identity` relates the last to fixed-path coverage. |',
          '| `e_W` | `regionExterior` | Optimal reverse transportation minus endpoint payment; may be signed. |',
          '| partial backbone `B` | `Network.Backbone` | This type imposes no nonsingleton hitting condition; genuine vertebrate pairs need the extra condition. |',
          '| `E_W` | `A → ℕ`, with `Augments` | Original labeled arcs, pointwise multiset sum, inherited copies retained. |',
          '| simple nice path | `LaminarPaths.path : Walk`, with `LaminarPaths.Simple` for classical inputs | The family has containment/crossing constraints; the classical source additionally supplies paths with no repeated vertex. |', '',
          '## Checked conclusions', '',
          'The main and path-transfer conclusions are proved under the explicit inputs above. '
          'The fixed canonical paths are selected once, projected with exact cost/coverage '
          'identities, and used by both initial walks and all regional calls. '
          '`ComponentRoutes` is constructed internally.', '',
          '`complete_two_initial_walks` completes both candidates and selects the cheaper '
          'output. This proves the existence and cost conclusion. The paper’s selection '
          'before completion belongs to its algorithmic implementation.', '',
          'The classical fixed-family route proves boundary internalization, the diameter '
          'upper-bound conversion, and the standard and refined parameter conversions. '
          'Its recursive regional estimate remains a named external input. The general '
          'theta range and Appendix A are outside the checked conclusions.', '',
          '## Checking this page against the paper', '',
          '```sh', 'lake build', 'python3 scripts/paper_map.py --paper PATH_TO_THE_LATEX_SOURCE', '```', '',
          'After an intentional mapping update, use `--write` to regenerate this file. The check '
          'rejects changed paper hashes, missing labels, unmapped numbered claims, unresolved Lean '
          'names, stale generated documentation, and `sorryAx` in the audited public theorem checks. '
          'It does not prove semantic equivalence between informal statements and Lean.', '']
output = '\n'.join(lines)
target = ROOT / 'docs/paper-map.md'
if args.write:
    target.write_text(output)
elif not target.exists() or target.read_text() != output:
    raise SystemExit('Generated map is stale; review and run with --write.')
print(f'Checked {len(data["entries"])} paper labels and {len(names)} Lean declarations; public checks contain no sorryAx.')
print('Explicit mathematical input assumptions remain; see docs/paper-map.md.')

"""Check the source, selected statements and replay data with the standard library."""
from pathlib import Path
import hashlib
import json
import re

root = Path(__file__).parent
solution = (root / 'Solution.lean').read_text()
challenge = (root / 'Challenge.lean').read_text()
config = json.loads((root / 'comparator.json').read_text())

def require(test, message):
    if not test:
        raise ValueError(message)

for text in [solution, challenge]:
    require(text.startswith('module\npublic import Mathlib\n@[expose] public section'), 'Module header')
require(not re.search(r'\b(sorry|admit|sorryAx|axiom|native_decide)\b', solution), 'Proof placeholder')
require(set(config['permitted_axioms']) == {'propext','Classical.choice','Quot.sound'}, 'Axioms')
require(config['enable_nanoda'] and not config['definition_names'], 'Comparator configuration')
names = re.findall(r'^theorem (\w+)', challenge, re.M)
require(config['theorem_names'] == ['RiemannLab.'+s for s in names], 'Targets')
require(len(names) == 13 and challenge.count('  sorry') == len(names), 'Challenge')
for name in names:
    header = re.search(r'^theorem '+name+r'\b.*?(?= := by\n  sorry)', challenge, re.M|re.S)
    require(header and header.group()+' :=' in solution, 'Header '+name)
for block in re.findall(r'^(?:noncomputable def|abbrev|def) \w+.*(?:\n .*)*', challenge, re.M):
    require(block in solution, 'Definition '+block[:40])
proofs = re.findall(r'^theorem (\w+)', solution, re.M)
require(len(proofs)==35 and all('#print axioms RiemannLab.'+s in solution for s in proofs), 'Axiom queries')
data = json.loads((root / 'root_trace_results.json').read_text())
require(hashlib.sha256((root/'root_trace_benchmark.py').read_bytes()).hexdigest() == data['source_sha256'], 'Pilot script')
require(len(data['cases'])==12 and all(c['status']=='PASS' for c in data['cases']), 'Pilot checks')
require(all(sum(c[key] for c in data['cases'])==v for key,v in data['totals'].items()), 'Pilot totals')
print('13 statements match. 35 theorem queries present. Finite data are consistent.')
print('This offline check does not elaborate Lean, run Comparator or authenticate results.')

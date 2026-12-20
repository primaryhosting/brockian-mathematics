"""Check the source, selected statements with the standard library."""
from pathlib import Path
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
require(config['theorem_names'] == ['Wheel.'+s for s in names], 'Targets')
require(len(names) == 9 and challenge.count('  sorry') == len(names), 'Challenge')
for name in names:
    header = re.search(r'^theorem '+name+r'\b.*?(?= := by\n  sorry)', challenge, re.M|re.S)
    require(header and header.group()+' :=' in solution, 'Header '+name)
for block in re.findall(r'^(?:noncomputable def|abbrev|def) \w+.*(?:\n .*)*', challenge, re.M):
    require(block in solution, 'Definition '+block[:40])
proofs = re.findall(r'^theorem (\w+)', solution, re.M)
require(len(proofs)==19 and all('#print axioms Wheel.'+s in solution for s in proofs), 'Axiom queries')

require(challenge.count('omit [NeZero M] in\ntheorem cap ')==1 and
        solution.count('omit [NeZero M] in\ntheorem cap ')==1, 'cap generality')
print('9 statements match. All 19 public theorems have axiom queries.')
print('This offline check does not elaborate Lean, run Comparator or authenticate results.')

"""Check the comparison inputs independently of the compiler."""
from pathlib import Path
import json,re
P=Path(__file__).parent
s=(P/'Solution.lean').read_text()
c=(P/'Challenge.lean').read_text()
targets=json.loads((P/'comparator.json').read_text())['theorem_names']
def require(test,name):
    if not test:raise ValueError(name)
require(not re.search(r'\b(sorry|admit|axiom|sorryAx|native_decide)\b',s),'placeholder')
require(c.count('  sorry')==len(targets)==18,'target count')
for name in targets:
    head=re.search(r'^theorem '+name.split('.')[-1]+r'\b.*?(?= := by\n  sorry)',c,re.M|re.S)
    require(head and head.group()+' :=' in s and '#print axioms '+name in s,name)
for block in re.findall(r'^def \w+.*(?:\n .*)*',c,re.M):
    require(block in s,block[:25])
require(len(re.findall(r'^theorem ',s,re.M))==s.count('#print axioms ')==47,'query count')
print('18 targets, matching definitions and statements, 47 public proof queries.')

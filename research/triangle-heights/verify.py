"""Verify coverage, triangular witnesses and their transcription to Lean.
Run after benchmark.py and generate.py. Only the Python standard library is needed.
"""
import csv
import re
import math
import json
from pathlib import Path

def check(ok, reason):
    if not ok:
        raise ValueError(reason)

N=1000000
areas={}
with open('triangles.csv') as f:
    reader=csv.reader(f)
    check(next(reader)==['s','a','b','c','d'],'triangle header')
    for row in reader:
        s,a,b,c,d=map(int,row)
        check(s not in areas and min(s,a,b,c,d)>0, row)
        check(a*a+b*b==c*c and a*b==2*s*d*d,row)
        areas[s]=(a,b,c,d)
source=Path('CertifiedAreas.lean').read_text()
lean_data=[tuple(map(int,t)) for t in re.findall(r'\((\d+),(\d+),(\d+),(\d+),(\d+)\)',source)]
check(lean_data==[(s,*v) for s,v in areas.items()],'Lean certificate data')
groups=re.findall(r'^def (batch\d+) : List Entry',source,re.M)
check(re.search(r'^def batches : List \(List Entry\) := \[(.*)\]',source,re.M).group(1).split(', ')==groups,'batch list')
check(len(areas)==17217, 'count of areas')

def source_rows(filename):
    with open(filename,newline='') as f:
        reader=csv.reader(f)
        check(next(reader)==['s','a','b','c','d'],'source header')
        entries=[tuple(map(int,row)) for row in reader]
    by_area={s:(a,b,c,d) for s,a,b,c,d in entries}
    check(len(entries)==len(by_area),'duplicate source area')
    return by_area

bounded=source_rows('heights/height.csv')
small=source_rows('small/small.csv')
check(len(bounded)==17187 and len(small)==73, 'source coverage')
check(set(areas)==set(bounded)|set(small),'union of sources')
for s,row in areas.items():
    choices=[src[s] for src in [bounded,small] if s in src]
    check(row in choices and row[3]==min(r[3] for r in choices),('merged minimum',s))
    check((s in bounded)==(row[3]<=10**6),('denominator partition',s))
check(len(set(small)-set(bounded))==30,'supplemental coverage')
mark=bytearray(b'\x01')*(N+1)
mark[0]=0
for i in range(2,math.isqrt(N)+1):
    for k in range(i*i,N+1,i*i):
        mark[k]=0
seen=0
with open('counts.csv') as f:
    reader=csv.reader(f)
    next(reader)
    for row in reader:
        s,x,y,e,o=map(int,row[:5])
        check(1<=s<=N and mark[s] and x==e+o and y==e, row)
        check(row[-1]==('unequal' if e!=o else 'positive' if x else 'zero'),row)
        if s in areas:
            check(e==o, row)
            seen+=1
        mark[s]=0
check(sum(mark)==0 and seen==len(areas),'coverage')
scaled=set()
for s in areas:
    for k in range(1,math.isqrt(N//s)+1):
        m=s*k*k
        check(m not in scaled, m)
        scaled.add(m)
check(len(scaled)==55521,'scaled areas')
stats=json.loads(Path('summary.json').read_text())
check(stats['certificates']['combined_scaled_areas']==len(scaled),'summary scale total')
check(stats['certificates']['combined_squarefree_areas']==len(areas),'summary area total')
check(stats['certificates']['earlier_areas_retained']==6460,'prior area retention')
print('All squarefree targets through 1,000,000 appear once.')
print('All 17,217 exact triangle certificates match the generated Lean source data.')
print('The bounded search contributes 17,187 areas and the supplemental file adds 30.')
print('Square scaling covers 55,521 distinct integer areas through 1,000,000.')

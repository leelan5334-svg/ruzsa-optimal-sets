"""复算总览里的例子及其转录。只用标准库，不代替一般定理的证明。"""
from pathlib import Path
from fractions import Fraction as F
from math import ceil, isqrt, log, sqrt
from itertools import combinations, permutations
import re, json, gzip, csv

HERE=Path(__file__).resolve().parents[1]
P=HERE/'problems'
src=(HERE/'RESULTS.md').read_text(encoding='utf8')
if not __debug__:raise SystemExit('Run without -O')

# 最大表示数不超过 4 蕴含 |A|^2 <= 4m，故只需检查至 8 个元素。
def census19():
    opt=5;sets=[]
    for k in range(1,1+isqrt(4*19)):
        if k*(k+1)//2<19:continue
        for sub in combinations(range(19),k):
            counts=[0]*19
            for x in sub:counts[2*x%19]+=1
            for x,y in combinations(sub,2):counts[(x+y)%19]+=2
            if 0 in counts or max(counts)>opt:continue
            if max(counts)<opt:sets=[];opt=max(counts)
            sets.append(sub)
    assert (opt,len(sets))==(4,114)
    orbit={tuple(sorted((a*x+b)%19 for x in sets[0])) for a in range(1,19) for b in range(19)}
    assert orbit==set(sets)
census19()
print('Ruzsa    模 19 穷举得到最优值 4，最优集合 114 个，恰为一个仿射轨道。')

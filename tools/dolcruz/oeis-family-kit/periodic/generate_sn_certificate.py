#!/usr/bin/env python3
"""Emit small finite-sum certificates for the periodic packing proof family.

The input Lean source supplies the exact packed integer tables. The output is
an inline fragment requiring its existing innerN, SN and b definitions. Every
proposed number is checked by kernel decide; Python output is not a proof.
Splitting each radius into one module can bound local verification memory.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import re


def row_values(source, classes, facets, start, count):
    tables={k:int(v) for k,v in re.findall(r'^def (\w+) : ℕ := (\d+)$',source,re.M)}
    def get(name,bits,offset,index):
        return ((tables[name]>>(bits*index))%(1<<bits))-offset
    rows=[]
    for n in range(start,start+count):
        row=[]
        for s in range(classes):
            total=0
            for i in range(facets):
                c0=get('CcT',5,16,s*facets+i)
                gcd=get('gcT',3,0,i)
                dh=get('dhT',4,0,i);dk=get('dkT',4,0,i)
                if min(gcd,dh,dk)<=0:
                    raise ValueError('the packing template requires positive divisors')
                if (n-c0)%gcd==0:
                    c=(n-c0)//gcd
                    hi=(get('uhT',3,4,i)*c+get('vhT',4,8,s*facets+i))//dh
                    lo=-((get('ukT',3,4,i)*c+get('vkT',4,8,s*facets+i))//dk)
                    total+=max(0,hi+1-lo)
            row.append(total)
        rows.append(row)
    return rows


def render(rows,classes,facets,start):
    count=len(rows)
    text=f'def rowCount (s : Fin {classes}) (n : ℤ) : ℕ := ∑ i : Fin {facets}, innerN s i n\n\n'
    for r,row in enumerate(rows):
        n=r+start
        for c,value in enumerate(row):
            text+=f'theorem row_{n}_{c} : rowCount {c} ({n} : ℤ) = {value} := by decide +kernel\n'
        text+=f'\ndef rowValues_{n} (s : Fin {classes}) : ℕ := {row}.getD s.val 0\n'
        text+=f'\ntheorem rowValues_ok_{n} (s : Fin {classes}) : rowCount s ({n} : ℤ) = rowValues_{n} s := by\n  fin_cases s\n'
        for c in range(classes):
            text+=f'  · exact row_{n}_{c}\n'
        text+=f'\ntheorem S_base{count}_{r} : SN ({n} : ℤ) = b {n} := by\n  calc\n    SN ({n} : ℤ) = ∑ s : Fin {classes}, rowValues_{n} s := by\n      apply Finset.sum_congr rfl\n      intro s _\n      exact rowValues_ok_{n} s\n    _ = b {n} := by decide +kernel\n\n'
    text+=f'theorem S_base{count} : ∀ r : Fin {count}, SN ((r.val + {start} : ℕ) : ℤ) = b (r.val + {start}) := by\n  intro r\n  fin_cases r\n'
    for r in range(count):
        text+=f'  · exact S_base{count}_{r}\n'
    return text+'\n'


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--classes',type=int,default=14)
    parser.add_argument('--facets',type=int,default=12)
    parser.add_argument('--start',type=int,default=6)
    parser.add_argument('--count',type=int,default=30)
    args=parser.parse_args()
    if min(args.classes,args.facets,args.count)<1 or args.start<0:
        parser.error('positive dimensions and count, and nonnegative start, are required')
    source=args.source.read_text()
    rows=row_values(source,args.classes,args.facets,args.start,args.count)
    output=render(rows,args.classes,args.facets,args.start)
    args.out.write_text(output)
    print(json.dumps({'class_certificates':args.classes*args.count,'radius_certificates':args.count,
        'source_sha256':hashlib.sha256(source.encode()).hexdigest(),
        'fragment_sha256':hashlib.sha256(output.encode()).hexdigest(),
        'status':'generated finite proof fragment; requires Lean checking'}))


if __name__=='__main__':
    main()

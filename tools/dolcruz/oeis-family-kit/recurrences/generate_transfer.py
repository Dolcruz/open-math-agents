#!/usr/bin/env python3
"""Emit a kernel-checkable all-n recurrence from an integer transfer system.

No OEIS statement is assumed from its initial terms. A source-specific counting
bridge is mandatory before treating the generated result as an OEIS solution.
The certificate is a vector identity, not a sample of scalar outputs.
"""
from __future__ import annotations
import argparse, hashlib, json, re
from pathlib import Path
import sympy as sp


def integer_matrix(value, name):
    if not isinstance(value, list) or not value or not all(isinstance(r,list) for r in value):
        raise ValueError(f'{name} must be a nonempty matrix')
    d=len(value)
    if not all(len(r)==d and all(type(v) is int for v in r) for r in value):
        raise ValueError(f'{name} must be a square integer matrix')
    return sp.Matrix(value)


def integer_vector(value, d, name):
    if not isinstance(value,list) or len(value)!=d or not all(type(v) is int for v in value):
        raise ValueError(f'{name} must have {d} integer entries')
    return sp.Matrix(value)


def normalize(data):
    """Turn a DFA into its letter-count matrix without trusting this bridge."""
    data=dict(data)
    if 'next' not in data:
        return data
    nxt=data['next']
    if not isinstance(nxt,list) or not nxt or not all(isinstance(r,list) for r in nxt):
        raise ValueError('next must be a nonempty rectangular transition table')
    d=len(nxt);alphabet=len(nxt[0])
    if alphabet<1 or not all(len(row)==alphabet and
        all(type(x) is int and 0<=x<d for x in row) for row in nxt):
        raise ValueError('next must use state indices between zero and dimension minus one')
    accept=data['accept'];start=data['start']
    if not isinstance(accept,list) or len(accept)!=d or not all(type(x) is bool for x in accept):
        raise ValueError('accept must have one Boolean entry per state')
    if type(start) is not int or not 0<=start<d:
        raise ValueError('start must be a state index')
    computed={'transition':[[row.count(j) for j in range(d)] for row in nxt],
              'initial':[int(x) for x in accept],
              'output':[int(i==start) for i in range(d)]}
    for k,v in computed.items():
        if k in data and data[k]!=v:
            raise ValueError(f'{k} disagrees with the supplied deterministic automaton')
        data[k]=v
    data['alphabet']=alphabet
    return data


def build_certificate(data):
    T=integer_matrix(data['transition'],'transition');d=T.rows
    v=integer_vector(data['initial'],d,'initial')
    w=integer_vector(data['output'],d,'output')
    supplied=data.get('coefficients')
    if supplied is not None:
        if not isinstance(supplied,list) or not supplied or not all(type(c) is int for c in supplied):
            raise ValueError('coefficients must be a nonempty integer vector')
        vectors=[v]
        for _ in supplied:
            vectors.append(T*vectors[-1])
        K=sp.Matrix.hstack(*vectors[:-1])
        if K*sp.Matrix(supplied)!=vectors[-1]:
            raise ValueError('supplied coefficients fail the exact vector certificate')
        return certificate_record(d,supplied,vectors,w)
    vectors=[v]
    for r in range(1,d+1):
        vectors.append(T*vectors[-1])
        K=sp.Matrix.hstack(*vectors[:-1])
        try:
            coeff,params=K.gauss_jordan_solve(vectors[-1])
        except ValueError:
            continue
        if params.rows:
            coeff=coeff.subs({s:0 for s in params})
        if not all(c.q==1 for c in coeff):
            if r<d:
                continue
            # The monic characteristic polynomial always provides an integral
            # fallback; this is still rechecked as an exact vector identity.
            coeff=sp.Matrix([-x for x in reversed(T.charpoly().all_coeffs()[1:])])
        c=[int(x) for x in coeff]
        assert K*sp.Matrix(c)==vectors[-1]
        expected=data.get('expected_coefficients')
        if expected is not None and expected!=c:
            raise ValueError(f'found coefficients {c}, not expected coefficients {expected}')
        return certificate_record(d,c,vectors,w)
    raise ValueError('No integral vector relation found; do not infer one from scalar samples')


def certificate_record(d,c,vectors,w):
    return {'dimension':d,'order':len(c),'coefficients':c,
            'vectors':[[int(x) for x in u] for u in vectors],
            'initial_output':[int((w.T*u)[0]) for u in vectors],
            'certificate':'T^r v = sum_j c[j] T^j v; exact integer equality'}


def vec(values):
    return '!['+', '.join(str(x) if x>=0 else '('+str(x)+')' for x in values)+']'


def render(data,cert,template):
    name=data['namespace']
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*',name):
        raise ValueError('namespace must be an alphanumeric Lean identifier')
    d=cert['dimension'];r=cert['order']
    rows='!['+', '.join(vec(x) for x in data['transition'])+']'
    source=template+f'''\nnamespace {name}\n\nopen TransferCertificate\n\ndef transition : Fin {d} → Fin {d} → ℤ := {rows}\ndef initial : Fin {d} → ℤ := {vec(data['initial'])}\ndef weight : Fin {d} → ℤ := {vec(data['output'])}\ndef coefficients : Fin {r} → ℤ := {vec(cert['coefficients'])}\n\nlemma certificate : orbit transition initial {r} =\n    fun k => ∑ j : Fin {r}, coefficients j * orbit transition initial j.val k := by\n  funext k\n  have verified : ∀ i : Fin {d}, orbit transition initial {r} i =\n      ∑ j : Fin {r}, coefficients j * orbit transition initial j.val i := by\n    decide\n  exact verified k\n\ntheorem recurrence (n : ℕ) : count transition initial weight (n + {r}) =\n    ∑ j : Fin {r}, coefficients j * count transition initial weight (n + j.val) :=\n  count_recurrence transition initial weight coefficients certificate n\n'''
    if 'next' in data:
        alphabet=data['alphabet']
        nexts='!['+', '.join(vec(x) for x in data['next'])+']'
        accepts='!['+', '.join(str(x).lower() for x in data['accept'])+']'
        source+=f'''\ndef next : Fin {d} → Fin {alphabet} → Fin {d} := {nexts}\ndef accept : Fin {d} → Bool := {accepts}\ndef start : Fin {d} := {data['start']}\n\nlemma matrix_matches : automatonMatrix next = transition := by\n  funext i j\n  have verified : ∀ a b : Fin {d}, automatonMatrix next a b = transition a b := by\n    decide\n  exact verified i j\n\nlemma terminal_matches : (fun j => if accept j then (1 : ℤ) else 0) = initial := by\n  funext j\n  have verified : ∀ k : Fin {d}, (if accept k then (1 : ℤ) else 0) = initial k := by\n    decide\n  exact verified j\n\n/-- An all-length result about the cardinality of an explicitly defined language. -/\ntheorem language_recurrence (n : ℕ) : languageCount next accept start (n + {r}) =\n    ∑ j : Fin {r}, coefficients j * languageCount next accept start (n + j.val) := by\n  apply TransferCertificate.language_recurrence next accept start coefficients\n  rw [matrix_matches, terminal_matches]\n  exact certificate\n'''
    source+=f'\nend {name}\n'
    source+=f'\n#print axioms {name}.recurrence\n'
    if 'next' in data:
        source+=f'#print axioms {name}.language_recurrence\n'
    return source


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',type=Path)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--template',type=Path,default=Path(__file__).with_name('TransferCertificate.lean'))
    args=p.parse_args()
    data=normalize(json.loads(args.input.read_text()));cert=build_certificate(data)
    out=render(data,cert,args.template.read_text());args.out.write_text(out)
    cert.update({'lean_sha256':hashlib.sha256(out.encode()).hexdigest(),
                 'input_sha256':hashlib.sha256(args.input.read_bytes()).hexdigest(),
                 'template_sha256':hashlib.sha256(args.template.read_bytes()).hexdigest(),
                 'theorems':[data['namespace']+'.recurrence']+
                    ([data['namespace']+'.language_recurrence'] if 'next' in data else []),
                 'source_bridge':data.get('source_bridge','NOT SUPPLIED; not an OEIS submission'),
                 'lean_status':'needs kernel compilation; external calculation is not a proof'})
    args.out.with_suffix('.certificate.json').write_text(json.dumps(cert,indent=2)+'\n')
    print(json.dumps({'order':cert['order'],'coefficients':cert['coefficients'],'file':str(args.out)}))

if __name__=='__main__':main()

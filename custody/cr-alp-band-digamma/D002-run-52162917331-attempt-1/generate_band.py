#!/usr/bin/env python3
"""Band (CR-ALP-049 modes 86..205) versions of the accepted 046 generators.

Usage: generate_band.py KIND ARGS...   KIND in atan, log, psi, digamma; ARGS as for the original.
Each runs the accepted generator's own text with only its frequency range changed (an exact,
counted string replacement), so the arithmetic and every check against the 046 routines stay
as reviewed for j = 1..85.
"""
import sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
EDITS={
 "atan":("generate_bulk_atan.py",[("for j in range(1,86):","for j in range(86,206):")]),
 "log":("generate_bulk_log.py",[("for j in range(1,86):","for j in range(86,206):")]),
 "psi":("generate_bulk_psi.py",[("assert js and all(1<=j<=85 for j in js)","assert js and all(86<=j<=205 for j in js)")]),
 "digamma":("generate_digamma.py",[("==list(range(1,86))","==list(range(86,206))")]),
}
kind=sys.argv[1];name,edits=EDITS[kind]
path=HERE/name;text=path.read_text()
for old,new in edits:
    assert text.count(old)==1,(name,old);text=text.replace(old,new)
sys.argv=[str(path)]+sys.argv[2:]
exec(compile(text,str(path),"exec"),{"__file__":str(path),"__name__":"__main__"})

"""Rerun the optional large experiment in a fresh directory. Does not overwrite supplied data."""
from pathlib import Path
from shutil import copyfile
from subprocess import run
import sys
from summary import SCHEDULE,ROOT

if __name__ == '__main__':
    new=Path(sys.argv[1] if len(sys.argv)>1 else 'reproduced').resolve()
    new.mkdir(parents=True,exist_ok=False)
    (new/'trials').mkdir()
    for p in ['experiment.cpp','moment.cpp','summary.py','reader.py','reader.in','validate.cjs','audit.py']:
        copyfile(ROOT/p,new/p)
    def command(*args,**kw):
        run(args,cwd=new,check=True,**kw)
    command('g++','-O3','-std=c++17','experiment.cpp','-lgmp','-o','experiment')
    command('g++','-O3','-std=c++17','moment.cpp','-o','moment')
    with (new/'moment.tsv').open('wb') as out:
        command('./moment',stdout=out)
    for t,n in SCHEDULE.items():
        print(t,n,flush=True)
        with (new/'trials'/f'{t}.tsv').open('wb') as out:
            command('./experiment',str(t),str(n),stdout=out)
    for script in ['summary.py','reader.py','audit.py']:
        command(sys.executable,script)

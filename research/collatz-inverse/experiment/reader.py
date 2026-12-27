"""Regenerate the standalone data reader after creating trials/*.tsv."""
from summary import ROOT,SCHEDULE,stats,read
from pathlib import Path
import json
import sys


def write(out,times):
    payload = {}
    for t in times:
        data = read(t)
        payload[t] = {}
        for g in 'UH':
            v, cells = stats(t,g,data)
            start = min(cells)
            w = [cells[j][1] if j in cells else 0 for j in range(start,max(cells)+1)]
            assert sum(w)<2**53
            payload[t][g] = dict(start=start,w=w,sum=sum(w),n=v[2],s=v[3:])
    tpl = (ROOT/'reader.in').read_text(encoding='utf-8')
    serial = json.dumps(payload,separators=(',',':'))
    file_content = tpl.replace('##TOTAL##',f'{4*sum(SCHEDULE[t] for t in times):,}').replace('##DATA##',serial)
    out.write_text(file_content,encoding='utf-8')
    print('Generated',out.name,'for',len(times),'dates,',out.stat().st_size,'bytes')


if __name__=='__main__':
    write(ROOT/'critical-experiment.html',list(SCHEDULE))

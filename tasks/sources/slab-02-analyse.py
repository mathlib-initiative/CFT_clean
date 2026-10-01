"""Slab-level ledger check (port-slab-02-finalize): every seamcheck row with a `needs_ours` entry, captured or not,
with the verdict of each needed definition and the number of dashboard/annotations.json keys for it.
Usage: python3 tasks/sources/slab-02-analyse.py [.lake/slab-02-seams.json]"""
import json,glob,os,sys
J=json.load(open(sys.argv[1] if len(sys.argv) > 1 else '.lake/slab-02-seams.json'))
led={}
for f in glob.glob('dashboard/definitions/*.json'):
    d=json.load(open(f)); led[d['definition']]=d
try:
    leg=json.load(open('dashboard/definitions.json'))
    for k,v in (leg.items() if isinstance(leg,dict) else []):
        led.setdefault(k,v)
except Exception as e: print('legacy',e)
ann=json.load(open('dashboard/annotations.json'))
print({k:J['summary'].get(k) for k in ['modules','lines','checked','fail','fail_declared','fail_hidden','not_captured','timed_out','partial','unmeasured_modules']})
tot=dict(chk=0,fail=0,hid=0,dec=0,hidours=0,decours=0,unc=0,uncours=0)
rows=[]
for m in J['modules']:
    mod=m['module']; fails=m.get('fails',[])
    hidours=[f for f in fails if not f['declared'] and f.get('needs_ours')]
    decours=[f for f in fails if f['declared'] and f.get('needs_ours')]
    unc=[f for f in fails if not f.get('captured')]
    uncours=[f for f in unc if f.get('needs_ours')]
    r=(mod,m['checked'],m['fail'],m['fail_hidden'],m['fail_declared'],len([f for f in hidours if f.get('captured')]),len([f for f in decours if f.get('captured')]),len(unc),len(uncours))
    rows.append(r)
    for f in hidours+decours:
        short=f['name'].split('.')[-1]
        nov=[c for c in f['needs_ours'] if c not in led]
        hasann=[k for k in ann if k.startswith(mod+'::') and k.endswith('::'+short)]
        print(('DECL' if f['declared'] else 'HID ')+(' ' if f.get('captured') else ' UNCAPT '),mod,short,'needs_ours=',f['needs_ours'],'noverdict=',nov,'verdicts=',[led[c].get('verdict') for c in f['needs_ours'] if c in led],'ann=',len(hasann))
for r in rows: print('ROW',*r)
print('TOTAL',[sum(r[i] for r in rows) for i in range(1,9)])

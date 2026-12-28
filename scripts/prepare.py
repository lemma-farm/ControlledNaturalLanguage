"""Pin PDF bytes, render source pages and prepare a private, ignored reader cache."""
import argparse, concurrent.futures, hashlib, json, shutil, subprocess
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
cache=ROOT/'.local'
def read(p):return json.loads(p.read_text())
catalog={row['id']:row for row in read(ROOT/'catalog.json')}
sources=read(ROOT/'sources.json')
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--download',action='store_true',help='Fetch missing editions from the URLs in catalog.json')
ap.add_argument('--aligned',type=Path,help='Import locally prepared source-aligned JSON and figures')
args=ap.parse_args()
for folder in ['pages','proofs','pdf','notes']:(cache/folder).mkdir(exist_ok=True,parents=True)
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def edition(key):
    path=cache/'pdf'/(key+'.pdf')
    if not path.exists() and args.download:
        url=catalog[key]['url'].split('#')[0]
        tmp=path.with_suffix('.download')
        subprocess.run(['curl','-fsSL','--retry','2',url,'-o',str(tmp)],check=True)
        if digest(tmp)!=sources[key]['sha256']:raise ValueError(key+' edition changed. Check page numbers and edition before using the new file.')
        tmp.replace(path)
    if not path.exists() or digest(path)!=sources[key]['sha256']:raise ValueError(key+' needs the pinned PDF. See --download.')
def render(item):
    key,number=item
    prefix=cache/'pages'/f'{key}-{number}'
    page=prefix.with_suffix('.png')
    doc=cache/'pdf'/(key+'.pdf')
    if not page.exists():
        subprocess.run(['pdftoppm','-png','-scale-to','1650','-f',str(number),'-l',str(number),'-singlefile',str(doc),str(prefix)],check=True,stderr=subprocess.DEVNULL)
    if page.stat().st_size<2048:raise ValueError(f'Check {page}')
    txt=prefix.with_suffix('.txt')
    subprocess.run(['pdftotext','-layout','-f',str(number),'-l',str(number),str(doc),str(txt)],check=True,stderr=subprocess.DEVNULL)
    return { 'page':number,'image':page.name,'characters':len(txt.read_text().strip()),'sha256':digest(page) }
keys=set(x['pdf'] for x in sources.values())
tasks=[(x['pdf'],p) for x in sources.values() for p in x['physicalPages']]
with concurrent.futures.ThreadPoolExecutor(max_workers=5) as pool:
    list(pool.map(edition,sorted(keys)))
    pages=dict(zip(tasks,pool.map(render,tasks)))
local={}
if args.aligned:
    figures=args.aligned/'figures'
    if figures.exists():shutil.copytree(figures,cache/'figures',dirs_exist_ok=True)
for id,source in sources.items():
    record=cache/'proofs'/(id+'.json')
    note=cache/'notes'/(id+'.md')
    if args.aligned:
        src=args.aligned/record.name
        if src.exists() and (args.aligned/note.name).exists():
            doc=read(src)
            if doc['kind']!='source' or not doc['insertions']:raise ValueError(id)
            shutil.copyfile(src,record)
            shutil.copyfile(args.aligned/note.name,note)
    local[id]={'pages':[pages[(source['pdf'],n)] for n in source['physicalPages']],'aligned':record.exists() and note.exists()}
(cache/'index.json').write_text(json.dumps(local,indent=2)+'\n')
print(f"{len(keys)} pinned PDFs, {len(local)} selections, {len(pages)} rendered pages, {sum(x['aligned'] for x in local.values())} imported readings.")

"""Generate a private entry point that also works without an HTTP server."""
from pathlib import Path
import json, sys
root=Path(__file__).resolve().parents[1]
def read(p):return json.loads(p.read_text())
index=read(root/'.local/index.json')
if '--page-only' not in sys.argv:
    files=[root/f for f in ('catalog.json','vocabulary.json','sources.json','.local/index.json','.local/coverage.json')]
    for name in ['definitions','proofs','fallbacks','.local/proofs']:
        files+=list((root/name).glob('*.json'))
    data={str(p.relative_to(root)):read(p) for p in files}
    data['experiments/roundtrip.json']=read(root/'experiments/roundtrip.json')
    data['experiments/Bolzano.lean']=(root/'experiments/Bolzano.lean').read_text()
    data['experiments/picard/reading.json']=read(root/'experiments/picard/reading.json')
    data['experiments/picard/Picard.lean']=(root/'experiments/picard/Picard.lean').read_text()
    (root/'.local/records.js').write_text('globalThis.localRecords='+json.dumps(data,ensure_ascii=True,separators=(',',':'))+';\n')
html=(root/'index.html').read_text().replace('<head>','<head>\n<script src=".local/records.js"></script>',1)
html=html.replace('Controlled Natural Language · Proof reader','Private source review · Controlled Natural Language')
if (root/'.local/editions.js').exists():html=html.replace('</head>','<script src=".local/editions.js"></script>\n</head>')
(root/'Local-reader.html').write_text(html)
print('Prepared private Local-reader.html for',len(index),'selections.')

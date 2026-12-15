import re,glob,json
# Run from audit/. The manuscript source is not part of this repository; P must point to a copy of main.tex.
T='../isabelle/frame_stewart/'
P='../paper/main.tex'
items={}
stop=re.compile(r'^\s*(proof|by |apply|using |unfolding |sorry|\.\s*$|done)')
for f in sorted(glob.glob(T+'*.thy')):
    th=f.split('/')[-1][:-4]
    L=open(f).read().split('\n')
    ctx=None
    for i,l in enumerate(L):
        m=re.match(r'^\s*(?:context|locale)\s+(\w+)',l)
        if m: ctx=m.group(1)
        m=re.match(r'^(\s*)(lemma|theorem|corollary|definition|fun|primrec|function|inductive_set|abbreviation)\s+(\w+)(.*)$',l)
        if m:
            kind,name=m.group(2),m.group(3)
            buf=[l.rstrip()]
            j=i+1
            if kind in('lemma','theorem','corollary'):
                while j<len(L) and not stop.match(L[j]) and not re.match(r'^\s*(lemma|theorem|corollary|definition|text|section|end)\b',L[j]):
                    buf.append(L[j].rstrip()); j+=1
            else:
                while j<len(L) and L[j].strip()!='' and not re.match(r'^\s*(lemma|theorem|corollary|definition|text|section|declare|termination|by )',L[j]):
                    buf.append(L[j].rstrip()); j+=1
            items[name]=dict(theory=th,kind=kind,line=i+1,text='\n'.join(buf),ctx=ctx)
json.dump(items,open('isa_items.json','w'),indent=1)
# paper statements by label
s=open(P).read()
paper={}
for m in re.finditer(r'\\begin\{(theorem|lemma|proposition|corollary|definition|remark|observation)\}(\[[^\]]*\])?\\label\{([^}]*)\}(.*?)\\end\{\1\}',s,re.S):
    paper[m.group(3)]=dict(env=m.group(1),title=(m.group(2) or '')[1:-1],body=m.group(4).strip())
json.dump(paper,open('paper_items.json','w'),indent=1)
print(len(items),len(paper)); print(sorted(paper))

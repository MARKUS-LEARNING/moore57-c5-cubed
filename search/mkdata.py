# usage: python3 mkdata.py DIR OUT   DIR holds gen.cpp's reps.txt, row3.txt, row4.txt; OUT receives the .lean files
import sys
src,d=sys.argv[1].rstrip('/')+'/',sys.argv[2].rstrip('/')+'/'
reps=[l.strip() for l in open(src+'reps.txt')]; s4=[l.strip() for l in open(src+'row4.txt')]
r3=[l.split() for l in open(src+'row3.txt')]; topS=r3[0][0]; ch=r3[1:]
assert len(reps)==62
H="-- generated certificate data\nimport FourRow.Core\nset_option maxRecDepth 100000\nset_option linter.all false\nnamespace FourRow\n"
with open(d+'Reps.lean','w') as f:
  f.write(H+"/-- the 62 representative third rows, 80 bits each -/\ndef REPS : Nat := 0x"+''.join(r[2:].rjust(20,'0') for r in reversed(reps))+"\n")
  for i,s in enumerate(s4): f.write(f"theorem rep4_{i} : check4 (rep REPS {i}) {s} = true := by decide +kernel\n")
  f.write("theorem reps_ok : ∀ i, i < 62 → ∃ s, check4 (rep REPS i) s = true\n")
  for i in range(62): f.write(f"  | {i}, _ => ⟨_, rep4_{i}⟩\n")
  f.write("  | n+62, h => absurd h (by omega)\nend FourRow\n")
N=8
order=sorted(range(len(ch)),key=lambda i:-len(ch[i][1])); b=[[] for _ in range(N)]; ld=[0]*N
for i in order:
  k=ld.index(min(ld)); b[k].append(i); ld[k]+=len(ch[i][1])
for k in range(N):
  with open(d+f'Chunk{k}.lean','w') as f:
    f.write(H.replace("import FourRow.Core","import FourRow.Reps"))
    for i in b[k]:
      f.write(f"theorem chunk{i} : chunks REPS [({ch[i][0]}, {ch[i][1]})] = true := by decide +kernel\n")
    f.write("end FourRow\n")
with open(d+'Top.lean','w') as f:
  f.write(H.replace("import FourRow.Core\n","".join(f"import FourRow.Chunk{k}\n" for k in range(N))))
  f.write("def masks : List Nat := ["+",\n ".join(c[0] for c in ch)+"]\n")
  f.write(f"theorem top_ok : top masks {topS} = true := by decide +kernel\n")
  f.write("theorem masks_ok : ∀ A ∈ masks, ∃ s, chunks REPS [(A, s)] = true := by\n  unfold masks\n  simp only [List.forall_mem_cons]\n  exact ⟨"+", ".join(f"⟨_, chunk{i}⟩" for i in range(len(ch)))+", fun _ h => absurd h List.not_mem_nil⟩\nend FourRow\n")

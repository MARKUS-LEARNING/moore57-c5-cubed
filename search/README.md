# Searches and certificate generator

The Lean proof does not trust anything in this folder. These programs found the four-row lemma, and made the
certificates that Lean then checks for itself.

| File | What it does | Recorded output |
|---|---|---|
| `search_4rows.cpp` | First search: builds rows one at a time, up to symmetry | `search_4rows.txt`: no fourth row |
| `clique.cpp` | Second search: tests every sign-compatible pair among 416,400 candidate rows | `clique.txt`: no compatible pair |
| `hs.py` | How C5×C5 acts on the Hoffman–Singleton graph | `hs.txt` |
| `gen.cpp`, `mkdata.py` | Write the certificate files in `lean/FourRow/` | |

`control.txt` records the second search with two of its four conditions switched off. It then reports many hits, which
shows that the program is able to find something.

```
g++ -O3 -pthread -o clique clique.cpp && ./clique
g++ -O3 -o search_4rows search_4rows.cpp && ./search_4rows 0 1
python3 hs.py
```

To rebuild the certificates (`Reps.lean`, `Chunk0.lean` to `Chunk7.lean`, `Top.lean`):

```
mkdir -p data out
g++ -O3 -fopenmp -o gen gen.cpp && (cd data && ../gen)
python3 mkdata.py data out
```

The files in `out` come out identical to those in `lean/FourRow/`.

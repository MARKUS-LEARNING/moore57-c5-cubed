# For each PSL(3,4)-type group G of degree 56: linear composition factors of F_p^56, p=3 and p=7, as signs on the generators.
LoadPackage("primgrp");
for i in [1..5] do G:=PrimitiveGroup(56,i); Print(G,"\n");
 for p in [3,7] do mats:=List(GeneratorsOfGroup(G),g->PermutationMat(g,56)*One(GF(p)));
  cf:=MTX.CollectedFactors(GModuleByMats(mats,GF(p)));
  for x in cf do if x[1].dimension=1 then v:=List(MTX.Generators(x[1]),m->Int(m[1][1]));
   Print("  p=",p," mult ",x[2]," signs ",List(v,function(a) if a=p-1 then return -1; fi; return a; end),"\n");fi;od;od;od;QUIT;

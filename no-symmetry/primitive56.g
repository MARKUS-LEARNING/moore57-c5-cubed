LoadPackage("primgrp");LoadPackage("ctbllib");
for n in [6,56] do Print("degree ",n,": ",NrPrimitiveGroups(n),"\n");
for i in [1..NrPrimitiveGroups(n)] do G:=PrimitiveGroup(n,i);
 if n=56 and Size(G)>10^12 then Print(i," ",G,"  2-transitive: 1+55\n");
 else st:=Stabilizer(G,1); Print(i," ",G," |G|=",Size(G)," suborbits ",SortedList(List(Orbits(st,[1..n]),Length)));
 t:=CharacterTable(G); pc:=NaturalCharacter(G); Print(" constituents ",List(ConstituentsOfCharacter(t,Character(t,List(ConjugacyClasses(t),c->n-NrMovedPoints(Representative(c))))),Degree),"\n");fi;od;od;
QUIT;

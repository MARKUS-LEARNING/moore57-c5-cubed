LoadPackage("primgrp");for i in [4,5] do G:=PrimitiveGroup(56,i);f:=OutputTextFile(Concatenation("fix",String(i),".txt"),false);SetPrintFormattingStatus(f,false);
N:=G; if i=4 then N:=Group(Concatenation(GeneratorsOfGroup(PrimitiveGroup(56,4)),GeneratorsOfGroup(Normalizer(SymmetricGroup(56),G))));fi;
Print(i," normaliser order ",Size(N),"\n");
for c in ConjugacyClasses(N) do r:=Representative(c);if r in G and NrMovedPoints(r)=56 then
 AppendTo(f,Order(r)," ",Size(c)," ",Length(GeneratorsOfGroup(Centralizer(N,r)))," ");for g in Concatenation([r],GeneratorsOfGroup(Centralizer(N,r))) do for x in ListPerm(g,56) do AppendTo(f,x-1," ");od;od;AppendTo(f,"\n");Print(Order(r)," ",Size(c)," cent ",Size(N)/Size(c),"\n");fi;od;CloseStream(f);od;QUIT;

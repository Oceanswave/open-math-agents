LoadPackage("smallgrp");;
for n in [1..127] do
  for j in [1..NumberSmallGroups(n)] do
    T := MultiplicationTable(SmallGroup(n,j));
    Print(n," ",j," ");
    for row in T do for x in row do Print(x-1," "); od; od;
    Print("\n");
  od;
od;
QUIT;

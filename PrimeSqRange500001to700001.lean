import PrimeSqBlock31250to31506
import PrimeSqBlock31506to31762
import PrimeSqBlock31762to32018
import PrimeSqBlock32018to32274
import PrimeSqBlock32274to32530
import PrimeSqBlock32530to32786
import PrimeSqBlock32786to33042
import PrimeSqBlock33042to33298
import PrimeSqBlock33298to33554
import PrimeSqBlock33554to33810
import PrimeSqBlock33810to34066
import PrimeSqBlock34066to34322
import PrimeSqBlock34322to34578
import PrimeSqBlock34578to34834
import PrimeSqBlock34834to35090
import PrimeSqBlock35090to35346
import PrimeSqBlock35346to35602
import PrimeSqBlock35602to35858
import PrimeSqBlock35858to36114
import PrimeSqBlock36114to36370
import PrimeSqBlock36370to36626
import PrimeSqBlock36626to36882
import PrimeSqBlock36882to37138
import PrimeSqBlock37138to37394
import PrimeSqBlock37394to37650
import PrimeSqBlock37650to37906
import PrimeSqBlock37906to38162
import PrimeSqBlock38162to38418
import PrimeSqBlock38418to38674
import PrimeSqBlock38674to38930
import PrimeSqBlock38930to39186
import PrimeSqBlock39186to39442
import PrimeSqBlock39442to39698
import PrimeSqBlock39698to39954
import PrimeSqBlock39954to40210
import PrimeSqBlock40210to40466
import PrimeSqBlock40466to40722
import PrimeSqBlock40722to40978
import PrimeSqBlock40978to41234
import PrimeSqBlock41234to41490
import PrimeSqBlock41490to41746
import PrimeSqBlock41746to42002
import PrimeSqBlock42002to42258
import PrimeSqBlock42258to42514
import PrimeSqBlock42514to42770
import PrimeSqBlock42770to43026
import PrimeSqBlock43026to43282
import PrimeSqBlock43282to43538
import PrimeSqBlock43538to43750
namespace PowerfulEuclid.Cube.Primitive
theorem primes500001to700001 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 500001≤p) (hi : p<700001) : SquareGoal p := by
  by_cases h31250 : p<504097
  · exact primeSqFrom31250 pr mod (by omega) h31250
  by_cases h31506 : p<508193
  · exact primeSqFrom31506 pr mod (by omega) h31506
  by_cases h31762 : p<512289
  · exact primeSqFrom31762 pr mod (by omega) h31762
  by_cases h32018 : p<516385
  · exact primeSqFrom32018 pr mod (by omega) h32018
  by_cases h32274 : p<520481
  · exact primeSqFrom32274 pr mod (by omega) h32274
  by_cases h32530 : p<524577
  · exact primeSqFrom32530 pr mod (by omega) h32530
  by_cases h32786 : p<528673
  · exact primeSqFrom32786 pr mod (by omega) h32786
  by_cases h33042 : p<532769
  · exact primeSqFrom33042 pr mod (by omega) h33042
  by_cases h33298 : p<536865
  · exact primeSqFrom33298 pr mod (by omega) h33298
  by_cases h33554 : p<540961
  · exact primeSqFrom33554 pr mod (by omega) h33554
  by_cases h33810 : p<545057
  · exact primeSqFrom33810 pr mod (by omega) h33810
  by_cases h34066 : p<549153
  · exact primeSqFrom34066 pr mod (by omega) h34066
  by_cases h34322 : p<553249
  · exact primeSqFrom34322 pr mod (by omega) h34322
  by_cases h34578 : p<557345
  · exact primeSqFrom34578 pr mod (by omega) h34578
  by_cases h34834 : p<561441
  · exact primeSqFrom34834 pr mod (by omega) h34834
  by_cases h35090 : p<565537
  · exact primeSqFrom35090 pr mod (by omega) h35090
  by_cases h35346 : p<569633
  · exact primeSqFrom35346 pr mod (by omega) h35346
  by_cases h35602 : p<573729
  · exact primeSqFrom35602 pr mod (by omega) h35602
  by_cases h35858 : p<577825
  · exact primeSqFrom35858 pr mod (by omega) h35858
  by_cases h36114 : p<581921
  · exact primeSqFrom36114 pr mod (by omega) h36114
  by_cases h36370 : p<586017
  · exact primeSqFrom36370 pr mod (by omega) h36370
  by_cases h36626 : p<590113
  · exact primeSqFrom36626 pr mod (by omega) h36626
  by_cases h36882 : p<594209
  · exact primeSqFrom36882 pr mod (by omega) h36882
  by_cases h37138 : p<598305
  · exact primeSqFrom37138 pr mod (by omega) h37138
  by_cases h37394 : p<602401
  · exact primeSqFrom37394 pr mod (by omega) h37394
  by_cases h37650 : p<606497
  · exact primeSqFrom37650 pr mod (by omega) h37650
  by_cases h37906 : p<610593
  · exact primeSqFrom37906 pr mod (by omega) h37906
  by_cases h38162 : p<614689
  · exact primeSqFrom38162 pr mod (by omega) h38162
  by_cases h38418 : p<618785
  · exact primeSqFrom38418 pr mod (by omega) h38418
  by_cases h38674 : p<622881
  · exact primeSqFrom38674 pr mod (by omega) h38674
  by_cases h38930 : p<626977
  · exact primeSqFrom38930 pr mod (by omega) h38930
  by_cases h39186 : p<631073
  · exact primeSqFrom39186 pr mod (by omega) h39186
  by_cases h39442 : p<635169
  · exact primeSqFrom39442 pr mod (by omega) h39442
  by_cases h39698 : p<639265
  · exact primeSqFrom39698 pr mod (by omega) h39698
  by_cases h39954 : p<643361
  · exact primeSqFrom39954 pr mod (by omega) h39954
  by_cases h40210 : p<647457
  · exact primeSqFrom40210 pr mod (by omega) h40210
  by_cases h40466 : p<651553
  · exact primeSqFrom40466 pr mod (by omega) h40466
  by_cases h40722 : p<655649
  · exact primeSqFrom40722 pr mod (by omega) h40722
  by_cases h40978 : p<659745
  · exact primeSqFrom40978 pr mod (by omega) h40978
  by_cases h41234 : p<663841
  · exact primeSqFrom41234 pr mod (by omega) h41234
  by_cases h41490 : p<667937
  · exact primeSqFrom41490 pr mod (by omega) h41490
  by_cases h41746 : p<672033
  · exact primeSqFrom41746 pr mod (by omega) h41746
  by_cases h42002 : p<676129
  · exact primeSqFrom42002 pr mod (by omega) h42002
  by_cases h42258 : p<680225
  · exact primeSqFrom42258 pr mod (by omega) h42258
  by_cases h42514 : p<684321
  · exact primeSqFrom42514 pr mod (by omega) h42514
  by_cases h42770 : p<688417
  · exact primeSqFrom42770 pr mod (by omega) h42770
  by_cases h43026 : p<692513
  · exact primeSqFrom43026 pr mod (by omega) h43026
  by_cases h43282 : p<696609
  · exact primeSqFrom43282 pr mod (by omega) h43282
  exact primeSqFrom43538 pr mod (by omega) (by omega)
end PowerfulEuclid.Cube.Primitive

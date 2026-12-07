import PrimeSqBlock12500to12564
import PrimeSqBlock12564to12628
import PrimeSqBlock12628to12692
import PrimeSqBlock12692to12756
import PrimeSqBlock12756to12820
import PrimeSqBlock12820to12884
import PrimeSqBlock12884to12948
import PrimeSqBlock12948to13012
import PrimeSqBlock13012to13076
import PrimeSqBlock13076to13140
import PrimeSqBlock13140to13204
import PrimeSqBlock13204to13268
import PrimeSqBlock13268to13332
import PrimeSqBlock13332to13396
import PrimeSqBlock13396to13460
import PrimeSqBlock13460to13524
import PrimeSqBlock13524to13588
import PrimeSqBlock13588to13652
import PrimeSqBlock13652to13716
import PrimeSqBlock13716to13780
import PrimeSqBlock13780to13844
import PrimeSqBlock13844to13908
import PrimeSqBlock13908to13972
import PrimeSqBlock13972to14036
import PrimeSqBlock14036to14100
import PrimeSqBlock14100to14164
import PrimeSqBlock14164to14228
import PrimeSqBlock14228to14292
import PrimeSqBlock14292to14356
import PrimeSqBlock14356to14420
import PrimeSqBlock14420to14484
import PrimeSqBlock14484to14548
import PrimeSqBlock14548to14612
import PrimeSqBlock14612to14676
import PrimeSqBlock14676to14740
import PrimeSqBlock14740to14804
import PrimeSqBlock14804to14868
import PrimeSqBlock14868to14932
import PrimeSqBlock14932to14996
import PrimeSqBlock14996to15060
import PrimeSqBlock15060to15124
import PrimeSqBlock15124to15188
import PrimeSqBlock15188to15252
import PrimeSqBlock15252to15316
import PrimeSqBlock15316to15380
import PrimeSqBlock15380to15444
import PrimeSqBlock15444to15508
import PrimeSqBlock15508to15572
import PrimeSqBlock15572to15625
namespace PowerfulEuclid.Cube.Primitive
theorem primes200001to250001 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 200001≤p) (hi : p<250001) : SquareGoal p := by
  by_cases h12500 : p<201025
  · exact primeSqFrom12500 pr mod (by omega) h12500
  by_cases h12564 : p<202049
  · exact primeSqFrom12564 pr mod (by omega) h12564
  by_cases h12628 : p<203073
  · exact primeSqFrom12628 pr mod (by omega) h12628
  by_cases h12692 : p<204097
  · exact primeSqFrom12692 pr mod (by omega) h12692
  by_cases h12756 : p<205121
  · exact primeSqFrom12756 pr mod (by omega) h12756
  by_cases h12820 : p<206145
  · exact primeSqFrom12820 pr mod (by omega) h12820
  by_cases h12884 : p<207169
  · exact primeSqFrom12884 pr mod (by omega) h12884
  by_cases h12948 : p<208193
  · exact primeSqFrom12948 pr mod (by omega) h12948
  by_cases h13012 : p<209217
  · exact primeSqFrom13012 pr mod (by omega) h13012
  by_cases h13076 : p<210241
  · exact primeSqFrom13076 pr mod (by omega) h13076
  by_cases h13140 : p<211265
  · exact primeSqFrom13140 pr mod (by omega) h13140
  by_cases h13204 : p<212289
  · exact primeSqFrom13204 pr mod (by omega) h13204
  by_cases h13268 : p<213313
  · exact primeSqFrom13268 pr mod (by omega) h13268
  by_cases h13332 : p<214337
  · exact primeSqFrom13332 pr mod (by omega) h13332
  by_cases h13396 : p<215361
  · exact primeSqFrom13396 pr mod (by omega) h13396
  by_cases h13460 : p<216385
  · exact primeSqFrom13460 pr mod (by omega) h13460
  by_cases h13524 : p<217409
  · exact primeSqFrom13524 pr mod (by omega) h13524
  by_cases h13588 : p<218433
  · exact primeSqFrom13588 pr mod (by omega) h13588
  by_cases h13652 : p<219457
  · exact primeSqFrom13652 pr mod (by omega) h13652
  by_cases h13716 : p<220481
  · exact primeSqFrom13716 pr mod (by omega) h13716
  by_cases h13780 : p<221505
  · exact primeSqFrom13780 pr mod (by omega) h13780
  by_cases h13844 : p<222529
  · exact primeSqFrom13844 pr mod (by omega) h13844
  by_cases h13908 : p<223553
  · exact primeSqFrom13908 pr mod (by omega) h13908
  by_cases h13972 : p<224577
  · exact primeSqFrom13972 pr mod (by omega) h13972
  by_cases h14036 : p<225601
  · exact primeSqFrom14036 pr mod (by omega) h14036
  by_cases h14100 : p<226625
  · exact primeSqFrom14100 pr mod (by omega) h14100
  by_cases h14164 : p<227649
  · exact primeSqFrom14164 pr mod (by omega) h14164
  by_cases h14228 : p<228673
  · exact primeSqFrom14228 pr mod (by omega) h14228
  by_cases h14292 : p<229697
  · exact primeSqFrom14292 pr mod (by omega) h14292
  by_cases h14356 : p<230721
  · exact primeSqFrom14356 pr mod (by omega) h14356
  by_cases h14420 : p<231745
  · exact primeSqFrom14420 pr mod (by omega) h14420
  by_cases h14484 : p<232769
  · exact primeSqFrom14484 pr mod (by omega) h14484
  by_cases h14548 : p<233793
  · exact primeSqFrom14548 pr mod (by omega) h14548
  by_cases h14612 : p<234817
  · exact primeSqFrom14612 pr mod (by omega) h14612
  by_cases h14676 : p<235841
  · exact primeSqFrom14676 pr mod (by omega) h14676
  by_cases h14740 : p<236865
  · exact primeSqFrom14740 pr mod (by omega) h14740
  by_cases h14804 : p<237889
  · exact primeSqFrom14804 pr mod (by omega) h14804
  by_cases h14868 : p<238913
  · exact primeSqFrom14868 pr mod (by omega) h14868
  by_cases h14932 : p<239937
  · exact primeSqFrom14932 pr mod (by omega) h14932
  by_cases h14996 : p<240961
  · exact primeSqFrom14996 pr mod (by omega) h14996
  by_cases h15060 : p<241985
  · exact primeSqFrom15060 pr mod (by omega) h15060
  by_cases h15124 : p<243009
  · exact primeSqFrom15124 pr mod (by omega) h15124
  by_cases h15188 : p<244033
  · exact primeSqFrom15188 pr mod (by omega) h15188
  by_cases h15252 : p<245057
  · exact primeSqFrom15252 pr mod (by omega) h15252
  by_cases h15316 : p<246081
  · exact primeSqFrom15316 pr mod (by omega) h15316
  by_cases h15380 : p<247105
  · exact primeSqFrom15380 pr mod (by omega) h15380
  by_cases h15444 : p<248129
  · exact primeSqFrom15444 pr mod (by omega) h15444
  by_cases h15508 : p<249153
  · exact primeSqFrom15508 pr mod (by omega) h15508
  exact primeSqFrom15572 pr mod (by omega) (by omega)
end PowerfulEuclid.Cube.Primitive

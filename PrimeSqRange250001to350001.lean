import PrimeSqBlock15625to15721
import PrimeSqBlock15721to15817
import PrimeSqBlock15817to15913
import PrimeSqBlock15913to16009
import PrimeSqBlock16009to16105
import PrimeSqBlock16105to16201
import PrimeSqBlock16201to16297
import PrimeSqBlock16297to16393
import PrimeSqBlock16393to16489
import PrimeSqBlock16489to16585
import PrimeSqBlock16585to16681
import PrimeSqBlock16681to16777
import PrimeSqBlock16777to16873
import PrimeSqBlock16873to16969
import PrimeSqBlock16969to17065
import PrimeSqBlock17065to17161
import PrimeSqBlock17161to17257
import PrimeSqBlock17257to17353
import PrimeSqBlock17353to17449
import PrimeSqBlock17449to17545
import PrimeSqBlock17545to17641
import PrimeSqBlock17641to17737
import PrimeSqBlock17737to17833
import PrimeSqBlock17833to17929
import PrimeSqBlock17929to18025
import PrimeSqBlock18025to18121
import PrimeSqBlock18121to18217
import PrimeSqBlock18217to18313
import PrimeSqBlock18313to18409
import PrimeSqBlock18409to18505
import PrimeSqBlock18505to18601
import PrimeSqBlock18601to18697
import PrimeSqBlock18697to18793
import PrimeSqBlock18793to18889
import PrimeSqBlock18889to18985
import PrimeSqBlock18985to19081
import PrimeSqBlock19081to19177
import PrimeSqBlock19177to19273
import PrimeSqBlock19273to19369
import PrimeSqBlock19369to19465
import PrimeSqBlock19465to19561
import PrimeSqBlock19561to19657
import PrimeSqBlock19657to19753
import PrimeSqBlock19753to19849
import PrimeSqBlock19849to19945
import PrimeSqBlock19945to20041
import PrimeSqBlock20041to20137
import PrimeSqBlock20137to20233
import PrimeSqBlock20233to20329
import PrimeSqBlock20329to20425
import PrimeSqBlock20425to20521
import PrimeSqBlock20521to20617
import PrimeSqBlock20617to20713
import PrimeSqBlock20713to20809
import PrimeSqBlock20809to20905
import PrimeSqBlock20905to21001
import PrimeSqBlock21001to21097
import PrimeSqBlock21097to21193
import PrimeSqBlock21193to21289
import PrimeSqBlock21289to21385
import PrimeSqBlock21385to21481
import PrimeSqBlock21481to21577
import PrimeSqBlock21577to21673
import PrimeSqBlock21673to21769
import PrimeSqBlock21769to21865
import PrimeSqBlock21865to21875
namespace PowerfulEuclid.Cube.Primitive
theorem primes250001to350001 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 250001≤p) (hi : p<350001) : SquareGoal p := by
  by_cases h15625 : p<251537
  · exact primeSqFrom15625 pr mod (by omega) h15625
  by_cases h15721 : p<253073
  · exact primeSqFrom15721 pr mod (by omega) h15721
  by_cases h15817 : p<254609
  · exact primeSqFrom15817 pr mod (by omega) h15817
  by_cases h15913 : p<256145
  · exact primeSqFrom15913 pr mod (by omega) h15913
  by_cases h16009 : p<257681
  · exact primeSqFrom16009 pr mod (by omega) h16009
  by_cases h16105 : p<259217
  · exact primeSqFrom16105 pr mod (by omega) h16105
  by_cases h16201 : p<260753
  · exact primeSqFrom16201 pr mod (by omega) h16201
  by_cases h16297 : p<262289
  · exact primeSqFrom16297 pr mod (by omega) h16297
  by_cases h16393 : p<263825
  · exact primeSqFrom16393 pr mod (by omega) h16393
  by_cases h16489 : p<265361
  · exact primeSqFrom16489 pr mod (by omega) h16489
  by_cases h16585 : p<266897
  · exact primeSqFrom16585 pr mod (by omega) h16585
  by_cases h16681 : p<268433
  · exact primeSqFrom16681 pr mod (by omega) h16681
  by_cases h16777 : p<269969
  · exact primeSqFrom16777 pr mod (by omega) h16777
  by_cases h16873 : p<271505
  · exact primeSqFrom16873 pr mod (by omega) h16873
  by_cases h16969 : p<273041
  · exact primeSqFrom16969 pr mod (by omega) h16969
  by_cases h17065 : p<274577
  · exact primeSqFrom17065 pr mod (by omega) h17065
  by_cases h17161 : p<276113
  · exact primeSqFrom17161 pr mod (by omega) h17161
  by_cases h17257 : p<277649
  · exact primeSqFrom17257 pr mod (by omega) h17257
  by_cases h17353 : p<279185
  · exact primeSqFrom17353 pr mod (by omega) h17353
  by_cases h17449 : p<280721
  · exact primeSqFrom17449 pr mod (by omega) h17449
  by_cases h17545 : p<282257
  · exact primeSqFrom17545 pr mod (by omega) h17545
  by_cases h17641 : p<283793
  · exact primeSqFrom17641 pr mod (by omega) h17641
  by_cases h17737 : p<285329
  · exact primeSqFrom17737 pr mod (by omega) h17737
  by_cases h17833 : p<286865
  · exact primeSqFrom17833 pr mod (by omega) h17833
  by_cases h17929 : p<288401
  · exact primeSqFrom17929 pr mod (by omega) h17929
  by_cases h18025 : p<289937
  · exact primeSqFrom18025 pr mod (by omega) h18025
  by_cases h18121 : p<291473
  · exact primeSqFrom18121 pr mod (by omega) h18121
  by_cases h18217 : p<293009
  · exact primeSqFrom18217 pr mod (by omega) h18217
  by_cases h18313 : p<294545
  · exact primeSqFrom18313 pr mod (by omega) h18313
  by_cases h18409 : p<296081
  · exact primeSqFrom18409 pr mod (by omega) h18409
  by_cases h18505 : p<297617
  · exact primeSqFrom18505 pr mod (by omega) h18505
  by_cases h18601 : p<299153
  · exact primeSqFrom18601 pr mod (by omega) h18601
  by_cases h18697 : p<300689
  · exact primeSqFrom18697 pr mod (by omega) h18697
  by_cases h18793 : p<302225
  · exact primeSqFrom18793 pr mod (by omega) h18793
  by_cases h18889 : p<303761
  · exact primeSqFrom18889 pr mod (by omega) h18889
  by_cases h18985 : p<305297
  · exact primeSqFrom18985 pr mod (by omega) h18985
  by_cases h19081 : p<306833
  · exact primeSqFrom19081 pr mod (by omega) h19081
  by_cases h19177 : p<308369
  · exact primeSqFrom19177 pr mod (by omega) h19177
  by_cases h19273 : p<309905
  · exact primeSqFrom19273 pr mod (by omega) h19273
  by_cases h19369 : p<311441
  · exact primeSqFrom19369 pr mod (by omega) h19369
  by_cases h19465 : p<312977
  · exact primeSqFrom19465 pr mod (by omega) h19465
  by_cases h19561 : p<314513
  · exact primeSqFrom19561 pr mod (by omega) h19561
  by_cases h19657 : p<316049
  · exact primeSqFrom19657 pr mod (by omega) h19657
  by_cases h19753 : p<317585
  · exact primeSqFrom19753 pr mod (by omega) h19753
  by_cases h19849 : p<319121
  · exact primeSqFrom19849 pr mod (by omega) h19849
  by_cases h19945 : p<320657
  · exact primeSqFrom19945 pr mod (by omega) h19945
  by_cases h20041 : p<322193
  · exact primeSqFrom20041 pr mod (by omega) h20041
  by_cases h20137 : p<323729
  · exact primeSqFrom20137 pr mod (by omega) h20137
  by_cases h20233 : p<325265
  · exact primeSqFrom20233 pr mod (by omega) h20233
  by_cases h20329 : p<326801
  · exact primeSqFrom20329 pr mod (by omega) h20329
  by_cases h20425 : p<328337
  · exact primeSqFrom20425 pr mod (by omega) h20425
  by_cases h20521 : p<329873
  · exact primeSqFrom20521 pr mod (by omega) h20521
  by_cases h20617 : p<331409
  · exact primeSqFrom20617 pr mod (by omega) h20617
  by_cases h20713 : p<332945
  · exact primeSqFrom20713 pr mod (by omega) h20713
  by_cases h20809 : p<334481
  · exact primeSqFrom20809 pr mod (by omega) h20809
  by_cases h20905 : p<336017
  · exact primeSqFrom20905 pr mod (by omega) h20905
  by_cases h21001 : p<337553
  · exact primeSqFrom21001 pr mod (by omega) h21001
  by_cases h21097 : p<339089
  · exact primeSqFrom21097 pr mod (by omega) h21097
  by_cases h21193 : p<340625
  · exact primeSqFrom21193 pr mod (by omega) h21193
  by_cases h21289 : p<342161
  · exact primeSqFrom21289 pr mod (by omega) h21289
  by_cases h21385 : p<343697
  · exact primeSqFrom21385 pr mod (by omega) h21385
  by_cases h21481 : p<345233
  · exact primeSqFrom21481 pr mod (by omega) h21481
  by_cases h21577 : p<346769
  · exact primeSqFrom21577 pr mod (by omega) h21577
  by_cases h21673 : p<348305
  · exact primeSqFrom21673 pr mod (by omega) h21673
  by_cases h21769 : p<349841
  · exact primeSqFrom21769 pr mod (by omega) h21769
  exact primeSqFrom21865 pr mod (by omega) (by omega)
end PowerfulEuclid.Cube.Primitive

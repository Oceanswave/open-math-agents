import CubeEnumerate
import CubeFactor
import CubeBatch0
import CubeBatch10
import CubeBatch20
import CubeBatch30
import CubeBatch40
import CubeBatch50
import CubeBatch60
import CubeBatch70
import CubeBatch80
import CubeBatch90
import CubeBatch100
import CubeBatch110
import CubeBatch120
import CubeBatch130
import CubeBatch140
import CubeBatch150
import CubeBatch160
import CubeBatch170
import CubeBatch180
import CubeBatch190
import CubeBatch200
import CubeBatch210
import CubeBatch220
import CubeBatch230
import CubeBatch240
import CubeBatch250
import CubeBatch260
import CubeBatch270
import CubeBatch280
import CubeBatch283
import CubeBatch286
import CubeBatch289
import CubeBatch292
import CubeBatch295
import CubeBatch298
import CubeBatch301
import CubeBatch304
import CubeBatch305
import DirectAll306
import DirectAll307
import DirectAll308
import DirectAll309
import DirectAll310
import DirectAll311
import DirectAll312
namespace PowerfulEuclid.Cube
private theorem joinGoals {a b : List ℕ} (ha : ∀ d∈a,Goal d) (hb : ∀ d∈b,Goal d) : ∀ d∈a++b,Goal d := by
  intro d h;rcases List.mem_append.mp h with h|h
  · exact ha _ h
  · exact hb _ h
def completed : List ℕ := ((((((rows0.map Row.D)++(rows10.map Row.D))++((rows20.map Row.D)++((rows30.map Row.D)++(rows40.map Row.D))))++(((rows50.map Row.D)++((rows60.map Row.D)++(rows70.map Row.D)))++((rows80.map Row.D)++((rows90.map Row.D)++(rows100.map Row.D)))))++((((rows110.map Row.D)++(rows120.map Row.D))++((rows130.map Row.D)++((rows140.map Row.D)++(rows150.map Row.D))))++(((rows160.map Row.D)++((rows170.map Row.D)++(rows180.map Row.D)))++((rows190.map Row.D)++((rows200.map Row.D)++(rows210.map Row.D))))))++(((((rows220.map Row.D)++(rows230.map Row.D))++((rows240.map Row.D)++((rows250.map Row.D)++(rows260.map Row.D))))++(((rows270.map Row.D)++((rows280.map Row.D)++(rows283.map Row.D)))++((rows286.map Row.D)++((rows289.map Row.D)++(rows292.map Row.D)))))++((((rows295.map Row.D)++((rows298.map Row.D)++(rows301.map Row.D)))++((rows304.map Row.D)++((rows305.map Row.D)++(rows306.map Row.D))))++(((rows307.map Row.D)++((rows308.map Row.D)++(rows309.map Row.D)))++((rows310.map Row.D)++((rows311.map Row.D)++(rows312.map Row.D)))))))
private theorem good : ∀ d∈completed,Goal d := (joinGoals (joinGoals (joinGoals (joinGoals (joinGoals all0 all10) (joinGoals all20 (joinGoals all30 all40))) (joinGoals (joinGoals all50 (joinGoals all60 all70)) (joinGoals all80 (joinGoals all90 all100)))) (joinGoals (joinGoals (joinGoals all110 all120) (joinGoals all130 (joinGoals all140 all150))) (joinGoals (joinGoals all160 (joinGoals all170 all180)) (joinGoals all190 (joinGoals all200 all210))))) (joinGoals (joinGoals (joinGoals (joinGoals all220 all230) (joinGoals all240 (joinGoals all250 all260))) (joinGoals (joinGoals all270 (joinGoals all280 all283)) (joinGoals all286 (joinGoals all289 all292)))) (joinGoals (joinGoals (joinGoals all295 (joinGoals all298 all301)) (joinGoals all304 (joinGoals all305 all306))) (joinGoals (joinGoals all307 (joinGoals all308 all309)) (joinGoals all310 (joinGoals all311 all312))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private def matchAll : Four.smalls.all (fun d => completed.contains d)=true := by decide +kernel

theorem covered {a c d : ℕ} (ha : Five.Good a) (hc : Five.Good c) (hd : Five.Good d)
    (ac : a<c) (cd : c<d) (small : d≤6569) (fit : a*c*d*d≤30071232849)
    (cut : (a*c*d)^3≤2*1325648472^2) : Goal (a*c*d) := by
  apply good
  simpa using List.all_eq_true.mp matchAll _ (Four.small_listed ha hc hd ac cd small fit cut)
end PowerfulEuclid.Cube

theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R2_H2_R1.H2 := by
  intro b k x y lo hi size small sq bp hk kp tail filt triangle xp xy yp cop eq cap
  obtain ⟨a,c,d,ha,ma,hc,mc,hd,md,ac,cd,cl,fit,div,cut⟩ := small
  obtain ⟨e,mem,factor⟩ := PowerfulEuclid.Cube.fourth sq size (by omega) ha hc hd ac cd div
  have clear := PowerfulEuclid.Cube.covered ⟨ha,ma⟩ ⟨hc,mc⟩ ⟨hd,md⟩ ac cd cl fit cut
  exact clear e k x y (Nat.prime_of_mem_primeFactors mem) (bp _ mem) (factor ▸ hi) xp xy yp cop (factor ▸ eq) (eq ▸ cap)

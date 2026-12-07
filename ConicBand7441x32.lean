import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve119057a0 : Chart := ⟨119057,32646328,24935897,867382572521,1594543444,4948988555812028,25703040677,47250909,2032,297998422197895293,26901,3945106080485030156,206829,28,3⟩
private def box119057a0 := curve119057a0.asBox
private theorem pass119057a0 : window curve119057a0 box119057a0 qs29 0 4=true := by decide +kernel
private theorem no119057a0 {u v:ℤ} : ¬ Parameters curve119057a0 u v := by
  apply misses (b:=box119057a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass119057a0
private def shape119057o0 : Shape 119057:=primeShape curve119057a0 (by
  constructor
  · change Nat.Prime 119057;norm_num
  · decide +kernel) no119057a0
theorem viaConic119057 : PowerfulEuclid.Cube.Primitive.SquareGoal 119057:=squareGoal (by decide +kernel) (clearNorm 119057 119057 (by norm_num) (by decide) (by decide) [shape119057o0] (by decide +kernel))
private def curve119089a0 : Chart := ⟨119089,40997385,2856088,2605319003630353,1214910996338655,14130979043674868100,719574008776187,335551375752262,-421168,-1643774275363021531566467,-442379,-1726558570833534604036494,206787,11,9⟩
private def box119089a0 := curve119089a0.asBox
private theorem pass119089a0 : window curve119089a0 box119089a0 qs29 0 10=true := by decide +kernel
private theorem no119089a0 {u v:ℤ} : ¬ Parameters curve119089a0 u v := by
  apply misses (b:=box119089a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass119089a0
private def shape119089o0 : Shape 119089:=primeShape curve119089a0 (by
  constructor
  · change Nat.Prime 119089;norm_num
  · decide +kernel) no119089a0
theorem viaConic119089 : PowerfulEuclid.Cube.Primitive.SquareGoal 119089:=squareGoal (by decide +kernel) (clearNorm 119089 119089 (by norm_num) (by decide) (by decide) [shape119089o0] (by decide +kernel))
private def curve119233a0 : Chart := ⟨119233,40366656,8100001,540631314467,108527616000,3220636242931128,-8783627102,-1763246197,-3032,158651274614183329,-11665,610378337194738962,206600,13,6⟩
private def box119233a0 := curve119233a0.asBox
private theorem pass119233a0 : window curve119233a0 box119233a0 qs29 0 7=true := by decide +kernel
private theorem no119233a0 {u v:ℤ} : ¬ Parameters curve119233a0 u v := by
  apply misses (b:=box119233a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass119233a0
private def shape119233o0 : Shape 119233:=primeShape curve119233a0 (by
  constructor
  · change Nat.Prime 119233;norm_num
  · decide +kernel) no119233a0
theorem viaConic119233 : PowerfulEuclid.Cube.Primitive.SquareGoal 119233:=squareGoal (by decide +kernel) (clearNorm 119233 119233 (by norm_num) (by decide) (by decide) [shape119233o0] (by decide +kernel))
private def curve119297a0 : Chart := ⟨119297,39715832,10975457,100432492781048631763652961,3183794486660317220791786,627040336785634232941906182866,-15541053126935964508043650,-492664454424160946222259,79816841173,-7744550542919201367825822032112933721422,-127364444754,12358048317525507800619925484102241682319,206517,10,8⟩
private def box119297a0 := curve119297a0.asBox
private theorem pass119297a0 : window curve119297a0 box119297a0 qs29 0 9=true := by decide +kernel
private theorem no119297a0 {u v:ℤ} : ¬ Parameters curve119297a0 u v := by
  apply misses (b:=box119297a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass119297a0
private def shape119297o0 : Shape 119297:=primeShape curve119297a0 (by
  constructor
  · change Nat.Prime 119297;norm_num
  · decide +kernel) no119297a0
theorem viaConic119297 : PowerfulEuclid.Cube.Primitive.SquareGoal 119297:=squareGoal (by decide +kernel) (clearNorm 119297 119297 (by norm_num) (by decide) (by decide) [shape119297o0] (by decide +kernel))
private def curve119489a0 : Chart := ⟨119489,40989895,5084012,347452062450640376,1271496376298205,2223479732152229629535,-136470893501710197,-499413488392384,-1348952,1178080079449343210145235289,9006385,-7865545072286762573986246307,206268,10,6⟩
private def box119489a0 := curve119489a0.asBox
private theorem pass119489a0 : window curve119489a0 box119489a0 qs29 0 7=true := by decide +kernel
private theorem no119489a0 {u v:ℤ} : ¬ Parameters curve119489a0 u v := by
  apply misses (b:=box119489a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass119489a0
private def shape119489o0 : Shape 119489:=primeShape curve119489a0 (by
  constructor
  · change Nat.Prime 119489;norm_num
  · decide +kernel) no119489a0
theorem viaConic119489 : PowerfulEuclid.Cube.Primitive.SquareGoal 119489:=squareGoal (by decide +kernel) (clearNorm 119489 119489 (by norm_num) (by decide) (by decide) [shape119489o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,3,0,5,3,109,43,3,5,199,3,0,13,3,101,0,3,7,5,3,19,23,3,5,7,3,37,0,3,47,11,3]
private def accepted : List ℕ:=[119057,119089,119233,119297,119489]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7441+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7441 {b : ℕ} (lo : 119057≤b) (hi : b<119569) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7441,by omega⟩
  have eq : 16*(7441+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact viaConic119057
  · exact viaConic119089
  · exact viaConic119233
  · exact viaConic119297
  · exact viaConic119489
#print axioms conicRange7441
end PrimeQuartic191889.AllSmall

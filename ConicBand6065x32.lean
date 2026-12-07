import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve97073a0 : Chart := ⟨97073,27176996,13272001,293287224355956,4550017962875,1517138696470169234,-49113819336611,-761945088804,-198653,50469729450173886276066,-28013,7116975485332318546669,241048,13,10⟩
private def box97073a0 := curve97073a0.asBox
private theorem pass97073a0 : window curve97073a0 box97073a0 qs29 0 11=true := by decide +kernel
private theorem no97073a0 {u v:ℤ} : ¬ Parameters curve97073a0 u v := by
  apply misses (b:=box97073a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass97073a0
private def shape97073o0 : Shape 97073:=primeShape curve97073a0 (by
  constructor
  · change Nat.Prime 97073;norm_num
  · decide +kernel) no97073a0
theorem viaConic97073 : PowerfulEuclid.Cube.Primitive.SquareGoal 97073:=squareGoal (by decide +kernel) (clearNorm 97073 97073 (by norm_num) (by decide) (by decide) [shape97073o0] (by decide +kernel))
private def curve97169a0 : Chart := ⟨97169,29651047,6186040,4163190344867061799063280312,1224006516268347355041465747,20160561702306565620985951243775,1924951481011951165327208125,565948938453898718495205623,35874440911,334411565758110838807201619852504163295419,1509721940890,14073208258908187443717465716723752984069619,240869,21,6⟩
private def box97169a0 := curve97169a0.asBox
private theorem pass97169a0 : window curve97169a0 box97169a0 qs29 0 7=true := by decide +kernel
private theorem no97169a0 {u v:ℤ} : ¬ Parameters curve97169a0 u v := by
  apply misses (b:=box97169a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass97169a0
private def shape97169o0 : Shape 97169:=primeShape curve97169a0 (by
  constructor
  · change Nat.Prime 97169;norm_num
  · decide +kernel) no97169a0
theorem viaConic97169 : PowerfulEuclid.Cube.Primitive.SquareGoal 97169:=squareGoal (by decide +kernel) (clearNorm 97169 97169 (by norm_num) (by decide) (by decide) [shape97169o0] (by decide +kernel))
private def curve97441a0 : Chart := ⟨97441,29949220,5312439,25808148946079,19107406006010,61435597338375120,-10950537026319,-8107375596091,32127,-837469154299298800601,-27722,722642011251755886023,240365,19,18⟩
private def box97441a0 := curve97441a0.asBox
private theorem pass97441a0 : window curve97441a0 box97441a0 qs29 0 19=true := by decide +kernel
private theorem no97441a0 {u v:ℤ} : ¬ Parameters curve97441a0 u v := by
  apply misses (b:=box97441a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤18 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass97441a0
private def shape97441o0 : Shape 97441:=primeShape curve97441a0 (by
  constructor
  · change Nat.Prime 97441;norm_num
  · decide +kernel) no97441a0
theorem viaConic97441 : PowerfulEuclid.Cube.Primitive.SquareGoal 97441:=squareGoal (by decide +kernel) (clearNorm 97441 97441 (by norm_num) (by decide) (by decide) [shape97441o0] (by decide +kernel))
private def shape97457o0 : Shape 97457:=badShape 97457 41 6595913 29700632 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape97457o1 : Shape 97457:=badShape 97457 41 19326697 23497072 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic97457 : PowerfulEuclid.Cube.Primitive.SquareGoal 97457:=squareGoal (by decide +kernel) (clearNorm 97457 41 (by norm_num) (by decide) (by decide) [shape97457o0,shape97457o1] (by decide +kernel))
private def ws : Array ℕ:=#[3,71,0,3,5,29,3,7,0,3,13,67,3,79,5,3,149,23,3,5,11,3,17,13,3,0,0,3,7,5,3,11]
private def accepted : List ℕ:=[97073,97169,97441,97457]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6065+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6065 {b : ℕ} (lo : 97041≤b) (hi : b<97553) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6065,by omega⟩
  have eq : 16*(6065+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact viaConic97073
  · exact viaConic97169
  · exact viaConic97441
  · exact viaConic97457
#print axioms conicRange6065
end PrimeQuartic191889.AllSmall

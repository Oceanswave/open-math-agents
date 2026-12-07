import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve108401a0 : Chart := ⟨108401,14303585,32698676,30386387691,85770880,114177132168965,-6444565024,-18190909,811,-19638780679015124,-1789,43321551954078985,221898,12,12⟩
private def box108401a0 := curve108401a0.asBox
private theorem pass108401a0 : window curve108401a0 box108401a0 qs29 0 13=true := by decide +kernel
private theorem no108401a0 {u v:ℤ} : ¬ Parameters curve108401a0 u v := by
  apply misses (b:=box108401a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass108401a0
private def shape108401o0 : Shape 108401:=primeShape curve108401a0 (by
  constructor
  · change Nat.Prime 108401;norm_num
  · decide +kernel) no108401a0
theorem viaConic108401 : PowerfulEuclid.Cube.Primitive.SquareGoal 108401:=squareGoal (by decide +kernel) (clearNorm 108401 108401 (by norm_num) (by decide) (by decide) [shape108401o0] (by decide +kernel))
private def curve108497a0 : Chart := ⟨108497,35358617,5191472,159098256348077592355689,541164422652425344,946047272658178333902110771,26679246516049320657152,90748065812061401,425906613,67567112767973804985862777041340795,10997982986,1744753272087182344191966778481031667,221750,19,4⟩
private def box108497a0 := curve108497a0.asBox
private theorem pass108497a0 : window curve108497a0 box108497a0 qs29 0 5=true := by decide +kernel
private theorem no108497a0 {u v:ℤ} : ¬ Parameters curve108497a0 u v := by
  apply misses (b:=box108497a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass108497a0
private def shape108497o0 : Shape 108497:=primeShape curve108497a0 (by
  constructor
  · change Nat.Prime 108497;norm_num
  · decide +kernel) no108497a0
theorem viaConic108497 : PowerfulEuclid.Cube.Primitive.SquareGoal 108497:=squareGoal (by decide +kernel) (clearNorm 108497 108497 (by norm_num) (by decide) (by decide) [shape108497o0] (by decide +kernel))
private def curve108529a0 : Chart := ⟨108529,33396183,12767480,58656433787025617,492070239028647,337871340255071709240,14966785013982933,125556720786356,2134033,183977770154434659878228767,-971404,-83746006663954327952918693,221701,12,8⟩
private def box108529a0 := curve108529a0.asBox
private theorem pass108529a0 : window curve108529a0 box108529a0 qs29 0 9=true := by decide +kernel
private theorem no108529a0 {u v:ℤ} : ¬ Parameters curve108529a0 u v := by
  apply misses (b:=box108529a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass108529a0
private def shape108529o0 : Shape 108529:=primeShape curve108529a0 (by
  constructor
  · change Nat.Prime 108529;norm_num
  · decide +kernel) no108529a0
theorem viaConic108529 : PowerfulEuclid.Cube.Primitive.SquareGoal 108529:=squareGoal (by decide +kernel) (clearNorm 108529 108529 (by norm_num) (by decide) (by decide) [shape108529o0] (by decide +kernel))
private def curve108769a0 : Chart := ⟨108769,34418647,10107900,497654529371459168,16905374803229643,2888634685409279008015,167065794846416189,5675241984123521,5404439,5240863170666931252160818387,6493743,6297197272182402308583841778,221334,12,8⟩
private def box108769a0 := curve108769a0.asBox
private theorem pass108769a0 : window curve108769a0 box108769a0 qs29 0 9=true := by decide +kernel
private theorem no108769a0 {u v:ℤ} : ¬ Parameters curve108769a0 u v := by
  apply misses (b:=box108769a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass108769a0
private def shape108769o0 : Shape 108769:=primeShape curve108769a0 (by
  constructor
  · change Nat.Prime 108769;norm_num
  · decide +kernel) no108769a0
theorem viaConic108769 : PowerfulEuclid.Cube.Primitive.SquareGoal 108769:=squareGoal (by decide +kernel) (clearNorm 108769 108769 (by norm_num) (by decide) (by decide) [shape108769o0] (by decide +kernel))
private def ws : Array ℕ:=#[5,3,131,7,3,5,0,3,13,11,3,83,0,3,0,5,3,7,31,3,5,13,3,109,7,3,23,19,3,0,5,3]
private def accepted : List ℕ:=[108401,108497,108529,108769]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6769+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6769 {b : ℕ} (lo : 108305≤b) (hi : b<108817) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6769,by omega⟩
  have eq : 16*(6769+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic108401
  · exact viaConic108497
  · exact viaConic108529
  · exact viaConic108769
#print axioms conicRange6769
end PrimeQuartic191889.AllSmall

import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve134417a0 : Chart := ⟨134417,42609913,24759488,1960612119391793,2792483258368,12787535066334139099,-897521543937731,-1278332343599,124177,-726910932197640892917393,-1003038,5871613000875019737552655,188837,29,2⟩
private def box134417a0 := curve134417a0.asBox
private theorem pass134417a0 : window curve134417a0 box134417a0 qs29 0 3=true := by decide +kernel
private theorem no134417a0 {u v:ℤ} : ¬ Parameters curve134417a0 u v := by
  apply misses (b:=box134417a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass134417a0
private def shape134417o0 : Shape 134417:=primeShape curve134417a0 (by
  constructor
  · change Nat.Prime 134417;norm_num
  · decide +kernel) no134417a0
theorem viaConic134417 : PowerfulEuclid.Cube.Primitive.SquareGoal 134417:=squareGoal (by decide +kernel) (clearNorm 134417 134417 (by norm_num) (by decide) (by decide) [shape134417o0] (by decide +kernel))
private def curve134513a0 : Chart := ⟨134513,37193609,32411104,1152060864885,30843090736,6857571427503841,-120625003336,-3229384867,-8611,6182809184650427250,-5717,4104879817517883241,188736,12,7⟩
private def box134513a0 := curve134513a0.asBox
private theorem pass134513a0 : window curve134513a0 box134513a0 qs29 0 8=true := by decide +kernel
private theorem no134513a0 {u v:ℤ} : ¬ Parameters curve134513a0 u v := by
  apply misses (b:=box134513a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass134513a0
private def shape134513o0 : Shape 134513:=primeShape curve134513a0 (by
  constructor
  · change Nat.Prime 134513;norm_num
  · decide +kernel) no134513a0
theorem viaConic134513 : PowerfulEuclid.Cube.Primitive.SquareGoal 134513:=squareGoal (by decide +kernel) (clearNorm 134513 134513 (by norm_num) (by decide) (by decide) [shape134513o0] (by decide +kernel))
private def curve134593a0 : Chart := ⟨134593,49173119,4493736,1800542353151909763,1407557635338158101,6262322455850841524384,-66752726644343764,-52183337927824801,-6093057,1414608735874967401066516978,-6686111,1552296495770466970013943887,188652,21,9⟩
private def box134593a0 := curve134593a0.asBox
private theorem pass134593a0 : window curve134593a0 box134593a0 qs29 0 10=true := by decide +kernel
private theorem no134593a0 {u v:ℤ} : ¬ Parameters curve134593a0 u v := by
  apply misses (b:=box134593a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass134593a0
private def shape134593o0 : Shape 134593:=primeShape curve134593a0 (by
  constructor
  · change Nat.Prime 134593;norm_num
  · decide +kernel) no134593a0
theorem viaConic134593 : PowerfulEuclid.Cube.Primitive.SquareGoal 134593:=squareGoal (by decide +kernel) (clearNorm 134593 134593 (by norm_num) (by decide) (by decide) [shape134593o0] (by decide +kernel))
private def curve134609a0 : Chart := ⟨134609,36382700,33396977,3177,100,18591350,413,13,0,1,1,2416815,188635,15,5⟩
private def box134609a0 := curve134609a0.asBox
private theorem pass134609a0 : window curve134609a0 box134609a0 qs29 0 6=true := by decide +kernel
private theorem no134609a0 {u v:ℤ} : ¬ Parameters curve134609a0 u v := by
  apply misses (b:=box134609a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass134609a0
private def shape134609o0 : Shape 134609:=primeShape curve134609a0 (by
  constructor
  · change Nat.Prime 134609;norm_num
  · decide +kernel) no134609a0
theorem viaConic134609 : PowerfulEuclid.Cube.Primitive.SquareGoal 134609:=squareGoal (by decide +kernel) (clearNorm 134609 134609 (by norm_num) (by decide) (by decide) [shape134609o0] (by decide +kernel))
private def curve134753a0 : Chart := ⟨134753,49360399,3232024,2911993192895321,2280421634765625,10906264369989462772,-756739613242777,-592613124966544,-402875,1141832637926052033005323,7488,-21222569761812665524403,188484,15,11⟩
private def box134753a0 := curve134753a0.asBox
private theorem pass134753a0 : window curve134753a0 box134753a0 qs29 0 12=true := by decide +kernel
private theorem no134753a0 {u v:ℤ} : ¬ Parameters curve134753a0 u v := by
  apply misses (b:=box134753a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass134753a0
private def shape134753o0 : Shape 134753:=primeShape curve134753a0 (by
  constructor
  · change Nat.Prime 134753;norm_num
  · decide +kernel) no134753a0
theorem viaConic134753 : PowerfulEuclid.Cube.Primitive.SquareGoal 134753:=squareGoal (by decide +kernel) (clearNorm 134753 134753 (by norm_num) (by decide) (by decide) [shape134753o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,3,7,5,3,11,0,3,5,7,3,0,0,3,13,89,3,367,5,3,67,0,3,5,163,3,109,11,3,19,7,3]
private def accepted : List ℕ:=[134417,134513,134593,134609,134753]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8401+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8401 {b : ℕ} (lo : 134417≤b) (hi : b<134929) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8401,by omega⟩
  have eq : 16*(8401+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic134417
  · exact viaConic134513
  · exact viaConic134593
  · exact viaConic134609
  · exact viaConic134753
#print axioms conicRange8401
end PrimeQuartic191889.AllSmall

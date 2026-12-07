import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve112481a0 : Chart := ⟨112481,37338095,5382704,559488743496239875816,159401733834195133265,3127145565004673938622695,-147486125513752450281,-42019691006594600579,-147879103,121903091251338260792457586103714,-314844129,259539527957747449979975591725535,215833,15,6⟩
private def box112481a0 := curve112481a0.asBox
private theorem pass112481a0 : window curve112481a0 box112481a0 qs29 0 7=true := by decide +kernel
private theorem no112481a0 {u v:ℤ} : ¬ Parameters curve112481a0 u v := by
  apply misses (b:=box112481a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass112481a0
private def shape112481o0 : Shape 112481:=primeShape curve112481a0 (by
  constructor
  · change Nat.Prime 112481;norm_num
  · decide +kernel) no112481a0
theorem viaConic112481 : PowerfulEuclid.Cube.Primitive.SquareGoal 112481:=squareGoal (by decide +kernel) (clearNorm 112481 112481 (by norm_num) (by decide) (by decide) [shape112481o0] (by decide +kernel))
private def curve112577a0 : Chart := ⟨112577,30624568,22110847,6350924795494687120888266113,738000574444654379955968742,31800516844482995001450670135354,-350342989780161571692170777,-40711130431560660090116341,262634982917,-460726522452799411508697806773184294619732,-1025033078360,1798160779446270428004624845868615370332307,215695,13,9⟩
private def box112577a0 := curve112577a0.asBox
private theorem pass112577a0 : window curve112577a0 box112577a0 qs29 0 10=true := by decide +kernel
private theorem no112577a0 {u v:ℤ} : ¬ Parameters curve112577a0 u v := by
  apply misses (b:=box112577a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass112577a0
private def shape112577o0 : Shape 112577:=primeShape curve112577a0 (by
  constructor
  · change Nat.Prime 112577;norm_num
  · decide +kernel) no112577a0
theorem viaConic112577 : PowerfulEuclid.Cube.Primitive.SquareGoal 112577:=squareGoal (by decide +kernel) (clearNorm 112577 112577 (by norm_num) (by decide) (by decide) [shape112577o0] (by decide +kernel))
private def curve112657a0 : Chart := ⟨112657,36680977,9181692,17067551957147,2045947437952,99450679574590317,5386295067833,645674120211,-20198,-633920841397630337743,55167,1731434352776664661960,215580,11,8⟩
private def box112657a0 := curve112657a0.asBox
private theorem pass112657a0 : window curve112657a0 box112657a0 qs29 0 9=true := by decide +kernel
private theorem no112657a0 {u v:ℤ} : ¬ Parameters curve112657a0 u v := by
  apply misses (b:=box112657a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass112657a0
private def shape112657o0 : Shape 112657:=primeShape curve112657a0 (by
  constructor
  · change Nat.Prime 112657;norm_num
  · decide +kernel) no112657a0
theorem viaConic112657 : PowerfulEuclid.Cube.Primitive.SquareGoal 112657:=squareGoal (by decide +kernel) (clearNorm 112657 112657 (by norm_num) (by decide) (by decide) [shape112657o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,79,29,3,5,0,3,59,131,3,31,0,3,7,5,3,0,11,3,5,7,3,47,23,3,13,101,3,11,5,3,29]
private def accepted : List ℕ:=[112481,112577,112657]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7025+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7025 {b : ℕ} (lo : 112401≤b) (hi : b<112913) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7025,by omega⟩
  have eq : 16*(7025+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact viaConic112481
  · exact viaConic112577
  · exact viaConic112657
#print axioms conicRange7025
end PrimeQuartic191889.AllSmall

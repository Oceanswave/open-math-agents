import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve101681a0 : Chart := ⟨101681,32036735,4993004,460848107099988,124907973961685,2393600906472663715,-139795873401917,-37890183437488,-90051,65384803722527524330762,261836,-190115550826661745684883,232808,13,9⟩
private def box101681a0 := curve101681a0.asBox
private theorem pass101681a0 : window curve101681a0 box101681a0 qs29 0 10=true := by decide +kernel
private theorem no101681a0 {u v:ℤ} : ¬ Parameters curve101681a0 u v := by
  apply misses (b:=box101681a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass101681a0
private def shape101681o0 : Shape 101681:=primeShape curve101681a0 (by
  constructor
  · change Nat.Prime 101681;norm_num
  · decide +kernel) no101681a0
theorem viaConic101681 : PowerfulEuclid.Cube.Primitive.SquareGoal 101681:=squareGoal (by decide +kernel) (clearNorm 101681 101681 (by norm_num) (by decide) (by decide) [shape101681o0] (by decide +kernel))
private def curve101873a0 : Chart := ⟨101873,32408521,2633776,190397713610860129752160013,70023858836309068972374000,972477058798542615233448184007,-27993818938228127619025723,-10295476707383484148670923,105954904668,-15149588985242200907535248926074410638051,92610102173,-13241529386472701490385646832025137875618,232479,12,11⟩
private def box101873a0 := curve101873a0.asBox
private theorem pass101873a0 : window curve101873a0 box101873a0 qs29 0 12=true := by decide +kernel
private theorem no101873a0 {u v:ℤ} : ¬ Parameters curve101873a0 u v := by
  apply misses (b:=box101873a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass101873a0
private def shape101873o0 : Shape 101873:=primeShape curve101873a0 (by
  constructor
  · change Nat.Prime 101873;norm_num
  · decide +kernel) no101873a0
theorem viaConic101873 : PowerfulEuclid.Cube.Primitive.SquareGoal 101873:=squareGoal (by decide +kernel) (clearNorm 101873 101873 (by norm_num) (by decide) (by decide) [shape101873o0] (by decide +kernel))
private def curve101921a0 : Chart := ⟨101921,19583044,25985545,22978389845759,7884864000,101639338571005742,-11057838841836,-3794415361,-48998,2396574016558102137029,-13345,652726238845827850497,232397,14,10⟩
private def box101921a0 := curve101921a0.asBox
private theorem pass101921a0 : window curve101921a0 box101921a0 qs29 0 11=true := by decide +kernel
private theorem no101921a0 {u v:ℤ} : ¬ Parameters curve101921a0 u v := by
  apply misses (b:=box101921a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass101921a0
private def shape101921o0 : Shape 101921:=primeShape curve101921a0 (by
  constructor
  · change Nat.Prime 101921;norm_num
  · decide +kernel) no101921a0
theorem viaConic101921 : PowerfulEuclid.Cube.Primitive.SquareGoal 101921:=squareGoal (by decide +kernel) (clearNorm 101921 101921 (by norm_num) (by decide) (by decide) [shape101921o0] (by decide +kernel))
private def curve102001a0 : Chart := ⟨102001,29200600,14441751,4414720983434924,1242310258555025,19121616304108746120,145317826745387,40892692334149,322654,203084737707737070150575,-876601,-551749812986480946868981,232260,17,8⟩
private def box102001a0 := curve102001a0.asBox
private theorem pass102001a0 : window curve102001a0 box102001a0 qs29 0 9=true := by decide +kernel
private theorem no102001a0 {u v:ℤ} : ¬ Parameters curve102001a0 u v := by
  apply misses (b:=box102001a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass102001a0
private def shape102001o0 : Shape 102001:=primeShape curve102001a0 (by
  constructor
  · change Nat.Prime 102001;norm_num
  · decide +kernel) no102001a0
theorem viaConic102001 : PowerfulEuclid.Cube.Primitive.SquareGoal 102001:=squareGoal (by decide +kernel) (clearNorm 102001 102001 (by norm_num) (by decide) (by decide) [shape102001o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,5,0,3,37,23,3,11,13,3,61,5,3,7,0,3,5,0,3,43,7,3,0,17,3,19,5,3,23,11,3,5]
private def accepted : List ℕ:=[101681,101873,101921,102001]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6353+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6353 {b : ℕ} (lo : 101649≤b) (hi : b<102161) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6353,by omega⟩
  have eq : 16*(6353+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic101681
  · exact viaConic101873
  · exact viaConic101921
  · exact viaConic102001
#print axioms conicRange6353
end PrimeQuartic191889.AllSmall

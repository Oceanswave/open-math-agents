import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve91457a0 : Chart := ⟨91457,27480607,3130112,169008235624,214921799,885845049419401,77978572345,99162594,4440,1814713810590417713,-2143,-875885517138573234,252066,13,8⟩
private def box91457a0 := curve91457a0.asBox
private theorem pass91457a0 : window curve91457a0 box91457a0 qs29 0 9=true := by decide +kernel
private theorem no91457a0 {u v:ℤ} : ¬ Parameters curve91457a0 u v := by
  apply misses (b:=box91457a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass91457a0
private def shape91457o0 : Shape 91457:=primeShape curve91457a0 (by
  constructor
  · change Nat.Prime 91457;norm_num
  · decide +kernel) no91457a0
theorem viaConic91457 : PowerfulEuclid.Cube.Primitive.SquareGoal 91457:=squareGoal (by decide +kernel) (clearNorm 91457 91457 (by norm_num) (by decide) (by decide) [shape91457o0] (by decide +kernel))
private def shape91681o0 : Shape 91681:=badShape 91681 17 11001079 25487100 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape91681o1 : Shape 91681:=badShape 91681 17 13513004 24249015 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic91681 : PowerfulEuclid.Cube.Primitive.SquareGoal 91681:=squareGoal (by decide +kernel) (clearNorm 91681 17 (by norm_num) (by decide) (by decide) [shape91681o0,shape91681o1] (by decide +kernel))
private def curve91841a0 : Chart := ⟨91841,22182536,16810495,10138283343387,352484500,47748373116540928,-4439991879439,-154368177,40739,-851896226275897405995,3728,-77956482278812575899,251275,12,12⟩
private def box91841a0 := curve91841a0.asBox
private theorem pass91841a0 : window curve91841a0 box91841a0 qs29 0 13=true := by decide +kernel
private theorem no91841a0 {u v:ℤ} : ¬ Parameters curve91841a0 u v := by
  apply misses (b:=box91841a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass91841a0
private def shape91841o0 : Shape 91841:=primeShape curve91841a0 (by
  constructor
  · change Nat.Prime 91841;norm_num
  · decide +kernel) no91841a0
theorem viaConic91841 : PowerfulEuclid.Cube.Primitive.SquareGoal 91841:=squareGoal (by decide +kernel) (clearNorm 91841 91841 (by norm_num) (by decide) (by decide) [shape91841o0] (by decide +kernel))
private def curve91873a0 : Chart := ⟨91873,27759951,2202904,1001699809,731160513,3128454186324,33333738,24330955,186,19363736773657,-311,-32377000734448,251210,20,13⟩
private def box91873a0 := curve91873a0.asBox
private theorem pass91873a0 : window curve91873a0 box91873a0 qs29 0 14=true := by decide +kernel
private theorem no91873a0 {u v:ℤ} : ¬ Parameters curve91873a0 u v := by
  apply misses (b:=box91873a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass91873a0
private def shape91873o0 : Shape 91873:=primeShape curve91873a0 (by
  constructor
  · change Nat.Prime 91873;norm_num
  · decide +kernel) no91873a0
theorem viaConic91873 : PowerfulEuclid.Cube.Primitive.SquareGoal 91873:=squareGoal (by decide +kernel) (clearNorm 91873 91873 (by norm_num) (by decide) (by decide) [shape91873o0] (by decide +kernel))
private def ws : Array ℕ:=#[19,3,7,0,3,191,5,3,239,7,3,5,139,3,43,37,3,0,47,3,11,5,3,7,13,3,5,0,3,0,7,3]
private def accepted : List ℕ:=[91457,91681,91841,91873]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5713+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5713 {b : ℕ} (lo : 91409≤b) (hi : b<91921) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5713,by omega⟩
  have eq : 16*(5713+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic91457
  · exact viaConic91681
  · exact viaConic91841
  · exact viaConic91873
#print axioms conicRange5713
end PrimeQuartic191889.AllSmall

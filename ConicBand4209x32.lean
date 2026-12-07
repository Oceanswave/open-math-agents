import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve67409a0 : Chart := ⟨67409,10326823,14130160,105758198206510222301148808,7520753299653262899496123,304042069577312695356538373095,45856366349483113807636741,3260971011056373422177093,-54744551915,-7217057752684944117067224476319153064638,139231139792,18355053456482653497614160609461917703773,316876,24,12⟩
private def box67409a0 := curve67409a0.asBox
private theorem pass67409a0 : window curve67409a0 box67409a0 qs29 0 13=true := by decide +kernel
private theorem no67409a0 {u v:ℤ} : ¬ Parameters curve67409a0 u v := by
  apply misses (b:=box67409a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass67409a0
private def shape67409o0 : Shape 67409:=primeShape curve67409a0 (by
  constructor
  · change Nat.Prime 67409;norm_num
  · decide +kernel) no67409a0
theorem viaConic67409 : PowerfulEuclid.Cube.Primitive.SquareGoal 67409:=squareGoal (by decide +kernel) (clearNorm 67409 67409 (by norm_num) (by decide) (by decide) [shape67409o0] (by decide +kernel))
private def curve67489a0 : Chart := ⟨67489,13994225,10562112,22569728625,9393438089,37619950816420,4316213191,1796392064,169,1215854141666887,-1633,-11748460433976488,316594,26,21⟩
private def box67489a0 := curve67489a0.asBox
private theorem pass67489a0 : window curve67489a0 box67489a0 qs29 0 22=true := by decide +kernel
private theorem no67489a0 {u v:ℤ} : ¬ Parameters curve67489a0 u v := by
  apply misses (b:=box67489a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤21 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass67489a0
private def shape67489o0 : Shape 67489:=primeShape curve67489a0 (by
  constructor
  · change Nat.Prime 67489;norm_num
  · decide +kernel) no67489a0
theorem viaConic67489 : PowerfulEuclid.Cube.Primitive.SquareGoal 67489:=squareGoal (by decide +kernel) (clearNorm 67489 67489 (by norm_num) (by decide) (by decide) [shape67489o0] (by decide +kernel))
private def curve67537a0 : Chart := ⟨67537,7373988,15927247,584032150932575222835679,1398589175018083803786,1577715412908443932374966168,4231159274074424584666,10132410602821486363,6174926174,70580227854193512518620957350206895,4329097081,49482155700328868199598809423791204,316425,25,12⟩
private def box67537a0 := curve67537a0.asBox
private theorem pass67537a0 : window curve67537a0 box67537a0 qs29 0 13=true := by decide +kernel
private theorem no67537a0 {u v:ℤ} : ¬ Parameters curve67537a0 u v := by
  apply misses (b:=box67537a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass67537a0
private def shape67537o0 : Shape 67537:=primeShape curve67537a0 (by
  constructor
  · change Nat.Prime 67537;norm_num
  · decide +kernel) no67537a0
theorem viaConic67537 : PowerfulEuclid.Cube.Primitive.SquareGoal 67537:=squareGoal (by decide +kernel) (clearNorm 67537 67537 (by norm_num) (by decide) (by decide) [shape67537o0] (by decide +kernel))
private def curve67601a0 : Chart := ⟨67601,17575220,202799,2898876929208658271,474552961764791890,11965668509816658044480,213980529438638243,35029115234921001,10570720,9336541163626520383112252693,13625757,12034888930562176038702610505,316201,32,5⟩
private def box67601a0 := curve67601a0.asBox
private theorem pass67601a0 : window curve67601a0 box67601a0 qs29 0 6=true := by decide +kernel
private theorem no67601a0 {u v:ℤ} : ¬ Parameters curve67601a0 u v := by
  apply misses (b:=box67601a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass67601a0
private def shape67601o0 : Shape 67601:=primeShape curve67601a0 (by
  constructor
  · change Nat.Prime 67601;norm_num
  · decide +kernel) no67601a0
theorem viaConic67601 : PowerfulEuclid.Cube.Primitive.SquareGoal 67601:=squareGoal (by decide +kernel) (clearNorm 67601 67601 (by norm_num) (by decide) (by decide) [shape67601o0] (by decide +kernel))
private def shape67729o0 : Shape 67729:=badShape 67729 89 10003292 14512815 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape67729o1 : Shape 67729:=badShape 67729 89 12108655 12808908 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic67729 : PowerfulEuclid.Cube.Primitive.SquareGoal 67729:=squareGoal (by decide +kernel) (clearNorm 67729 89 (by norm_num) (by decide) (by decide) [shape67729o0,shape67729o1] (by decide +kernel))
private def curve67777a0 : Chart := ⟨67777,13697252,11123577,12847135788,203330153,46925854494158,-1530811877,-24227985,-1142,6385483723241805,-611,3416401536690668,315585,19,13⟩
private def box67777a0 := curve67777a0.asBox
private theorem pass67777a0 : window curve67777a0 box67777a0 qs29 0 14=true := by decide +kernel
private theorem no67777a0 {u v:ℤ} : ¬ Parameters curve67777a0 u v := by
  apply misses (b:=box67777a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass67777a0
private def shape67777o0 : Shape 67777:=primeShape curve67777a0 (by
  constructor
  · change Nat.Prime 67777;norm_num
  · decide +kernel) no67777a0
theorem viaConic67777 : PowerfulEuclid.Cube.Primitive.SquareGoal 67777:=squareGoal (by decide +kernel) (clearNorm 67777 67777 (by norm_num) (by decide) (by decide) [shape67777o0] (by decide +kernel))
private def ws : Array ℕ:=#[5,7,3,19,0,3,11,13,3,0,5,3,0,43,3,5,0,3,47,61,3,53,7,3,0,5,3,0,11,3,5,179]
private def accepted : List ℕ:=[67409,67489,67537,67601,67729,67777]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4209+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4209 {b : ℕ} (lo : 67345≤b) (hi : b<67857) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4209,by omega⟩
  have eq : 16*(4209+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic67409
  · exact viaConic67489
  · exact viaConic67537
  · exact viaConic67601
  · exact viaConic67729
  · exact viaConic67777
#print axioms conicRange4209
end PrimeQuartic191889.AllSmall

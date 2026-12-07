import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve149873a0 : Chart := ⟨149873,44824169,36840584,3279308557,4824875,21928661590384,271403287,399318,217,393826268183512,915,1660603849713887,174034,15,4⟩
private def box149873a0 := curve149873a0.asBox
private theorem pass149873a0 : window curve149873a0 box149873a0 qs29 0 5=true := by decide +kernel
private theorem no149873a0 {u v:ℤ} : ¬ Parameters curve149873a0 u v := by
  apply misses (b:=box149873a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass149873a0
private def shape149873o0 : Shape 149873:=primeShape curve149873a0 (by
  constructor
  · change Nat.Prime 149873;norm_num
  · decide +kernel) no149873a0
theorem viaConic149873 : PowerfulEuclid.Cube.Primitive.SquareGoal 149873:=squareGoal (by decide +kernel) (clearNorm 149873 149873 (by norm_num) (by decide) (by decide) [shape149873o0] (by decide +kernel))
private def curve149921a0 : Chart := ⟨149921,25819081,51990820,13537861,531441,63059989580,-4517333,-177332,-19,399797018619,-27,568132605406,173992,13,7⟩
private def box149921a0 := curve149921a0.asBox
private theorem pass149921a0 : window curve149921a0 box149921a0 qs29 0 8=true := by decide +kernel
private theorem no149921a0 {u v:ℤ} : ¬ Parameters curve149921a0 u v := by
  apply misses (b:=box149921a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass149921a0
private def shape149921o0 : Shape 149921:=primeShape curve149921a0 (by
  constructor
  · change Nat.Prime 149921;norm_num
  · decide +kernel) no149921a0
theorem viaConic149921 : PowerfulEuclid.Cube.Primitive.SquareGoal 149921:=squareGoal (by decide +kernel) (clearNorm 149921 149921 (by norm_num) (by decide) (by decide) [shape149921o0] (by decide +kernel))
private def curve149953a0 : Chart := ⟨149953,55158444,18148679,4871368865533,5508322794,36165552317038296,913083904602,1032473833,-3351,-22715860922473403042,28033,190030954711935812437,173965,9,6⟩
private def box149953a0 := curve149953a0.asBox
private theorem pass149953a0 : window curve149953a0 box149953a0 qs29 0 7=true := by decide +kernel
private theorem no149953a0 {u v:ℤ} : ¬ Parameters curve149953a0 u v := by
  apply misses (b:=box149953a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass149953a0
private def shape149953o0 : Shape 149953:=primeShape curve149953a0 (by
  constructor
  · change Nat.Prime 149953;norm_num
  · decide +kernel) no149953a0
theorem viaConic149953 : PowerfulEuclid.Cube.Primitive.SquareGoal 149953:=squareGoal (by decide +kernel) (clearNorm 149953 149953 (by norm_num) (by decide) (by decide) [shape149953o0] (by decide +kernel))
private def curve149969a0 : Chart := ⟨149969,34563697,46671820,128718416184528886917709,19152860781215104665201,574338446188358064827549780,-18990669915284112605393,-2825746834143878343488,1131163234,-95850143549075157167620175997992147,3593449529,-304494208119750921739722752950510046,173951,12,8⟩
private def box149969a0 := curve149969a0.asBox
private theorem pass149969a0 : window curve149969a0 box149969a0 qs29 0 9=true := by decide +kernel
private theorem no149969a0 {u v:ℤ} : ¬ Parameters curve149969a0 u v := by
  apply misses (b:=box149969a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass149969a0
private def shape149969o0 : Shape 149969:=primeShape curve149969a0 (by
  constructor
  · change Nat.Prime 149969;norm_num
  · decide +kernel) no149969a0
theorem viaConic149969 : PowerfulEuclid.Cube.Primitive.SquareGoal 149969:=squareGoal (by decide +kernel) (clearNorm 149969 149969 (by norm_num) (by decide) (by decide) [shape149969o0] (by decide +kernel))
private def ws : Array ℕ:=#[19,3,11,5,3,277,0,3,5,0,3,0,0,3]
private def accepted : List ℕ:=[149873,149921,149953,149969]
private theorem casesOk : ∀ i : Fin 14, let d:=16*(9361+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange9361 {b : ℕ} (lo : 149777≤b) (hi : b<150001) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 14:=⟨b/16-9361,by omega⟩
  have eq : 16*(9361+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic149873
  · exact viaConic149921
  · exact viaConic149953
  · exact viaConic149969
#print axioms conicRange9361
end PrimeQuartic191889.AllSmall

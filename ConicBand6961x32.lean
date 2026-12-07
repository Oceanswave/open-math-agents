import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve111409a0 : Chart := ⟨111409,35815780,10001727,35172678842582982215,1034450735521235648,208667636650152949797990,291269056624611108,8566407216476279,28303721,48908859368617846566334336392,99111967,171265582209141082350747877265,217389,13,7⟩
private def box111409a0 := curve111409a0.asBox
private theorem pass111409a0 : window curve111409a0 box111409a0 qs29 0 8=true := by decide +kernel
private theorem no111409a0 {u v:ℤ} : ¬ Parameters curve111409a0 u v := by
  apply misses (b:=box111409a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass111409a0
private def shape111409o0 : Shape 111409:=primeShape curve111409a0 (by
  constructor
  · change Nat.Prime 111409;norm_num
  · decide +kernel) no111409a0
theorem viaConic111409 : PowerfulEuclid.Cube.Primitive.SquareGoal 111409:=squareGoal (by decide +kernel) (clearNorm 111409 111409 (by norm_num) (by decide) (by decide) [shape111409o0] (by decide +kernel))
private def curve111521a0 : Chart := ⟨111521,11448785,35438744,538325573068682269,114016563055232,1820286672268757582021,-37594214542666741,-7962399238219,809617,-102918965486476219973082391,-28721791,3651130122809653597363812840,217225,87,1⟩
private def box111521a0 := curve111521a0.asBox
private theorem pass111521a0 : window curve111521a0 box111521a0 qs29 0 2=true := by decide +kernel
private theorem no111521a0 {u v:ℤ} : ¬ Parameters curve111521a0 u v := by
  apply misses (b:=box111521a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass111521a0
private def shape111521o0 : Shape 111521:=primeShape curve111521a0 (by
  constructor
  · change Nat.Prime 111521;norm_num
  · decide +kernel) no111521a0
theorem viaConic111521 : PowerfulEuclid.Cube.Primitive.SquareGoal 111521:=squareGoal (by decide +kernel) (clearNorm 111521 111521 (by norm_num) (by decide) (by decide) [shape111521o0] (by decide +kernel))
private def curve111697a0 : Chart := ⟨111697,6619833,36738728,16536840945217,805512375767,28761872358408904,2291791126713,111633541216,13343,53185485123771413385,-29790,-118743581041531170257,216968,26,10⟩
private def box111697a0 := curve111697a0.asBox
private theorem pass111697a0 : window curve111697a0 box111697a0 qs29 0 11=true := by decide +kernel
private theorem no111697a0 {u v:ℤ} : ¬ Parameters curve111697a0 u v := by
  apply misses (b:=box111697a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass111697a0
private def shape111697o0 : Shape 111697:=primeShape curve111697a0 (by
  constructor
  · change Nat.Prime 111697;norm_num
  · decide +kernel) no111697a0
theorem viaConic111697 : PowerfulEuclid.Cube.Primitive.SquareGoal 111697:=squareGoal (by decide +kernel) (clearNorm 111697 111697 (by norm_num) (by decide) (by decide) [shape111697o0] (by decide +kernel))
private def shape111809o0 : Shape 111809:=badShape 111809 17 20704255 31130152 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape111809o1 : Shape 111809:=badShape 111809 17 23735360 28885727 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic111809 : PowerfulEuclid.Cube.Primitive.SquareGoal 111809:=squareGoal (by decide +kernel) (clearNorm 111809 17 (by norm_num) (by decide) (by decide) [shape111809o0,shape111809o1] (by decide +kernel))
private def shape111841o0 : Shape 111841:=badShape 111841 97 14475095 34488036 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape111841o1 : Shape 111841:=badShape 111841 97 19267380 32058089 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic111841 : PowerfulEuclid.Cube.Primitive.SquareGoal 111841:=squareGoal (by decide +kernel) (clearNorm 111841 97 (by norm_num) (by decide) (by decide) [shape111841o0,shape111841o1] (by decide +kernel))
private def curve111857a0 : Chart := ⟨111857,35653772,11329697,466330567,35653772,2707646766902,79986798,6115471,-14,-6501962651729,-419,-194594453648175,216735,15,6⟩
private def box111857a0 := curve111857a0.asBox
private theorem pass111857a0 : window curve111857a0 box111857a0 qs29 0 7=true := by decide +kernel
private theorem no111857a0 {u v:ℤ} : ¬ Parameters curve111857a0 u v := by
  apply misses (b:=box111857a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass111857a0
private def shape111857o0 : Shape 111857:=primeShape curve111857a0 (by
  constructor
  · change Nat.Prime 111857;norm_num
  · decide +kernel) no111857a0
theorem viaConic111857 : PowerfulEuclid.Cube.Primitive.SquareGoal 111857:=squareGoal (by decide +kernel) (clearNorm 111857 111857 (by norm_num) (by decide) (by decide) [shape111857o0] (by decide +kernel))
private def ws : Array ℕ:=#[7,3,0,5,3,227,19,3,5,0,3,13,31,3,7,11,3,311,5,3,0,7,3,5,13,3,11,0,3,0,0,3]
private def accepted : List ℕ:=[111409,111521,111697,111809,111841,111857]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6961+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6961 {b : ℕ} (lo : 111377≤b) (hi : b<111889) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6961,by omega⟩
  have eq : 16*(6961+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic111409
  · exact viaConic111521
  · exact viaConic111697
  · exact viaConic111809
  · exact viaConic111841
  · exact viaConic111857
#print axioms conicRange6961
end PrimeQuartic191889.AllSmall

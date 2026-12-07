import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def shape123713o0 : Shape 123713:=badShape 123713 193 19416616 38941121 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape123713o1 : Shape 123713:=badShape 123713 193 20455216 38405729 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic123713 : PowerfulEuclid.Cube.Primitive.SquareGoal 123713:=squareGoal (by decide +kernel) (clearNorm 123713 193 (by norm_num) (by decide) (by decide) [shape123713o0,shape123713o1] (by decide +kernel))
private def curve123953a0 : Chart := ⟨123953,43562464,2601641,14896266619,8019000,98314965080948,35255798,18979,-1465,-340886942652134,-704,-163811882339319,200671,8,7⟩
private def box123953a0 := curve123953a0.asBox
private theorem pass123953a0 : window curve123953a0 box123953a0 qs29 0 8=true := by decide +kernel
private theorem no123953a0 {u v:ℤ} : ¬ Parameters curve123953a0 u v := by
  apply misses (b:=box123953a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass123953a0
private def shape123953o0 : Shape 123953:=primeShape curve123953a0 (by
  constructor
  · change Nat.Prime 123953;norm_num
  · decide +kernel) no123953a0
theorem viaConic123953 : PowerfulEuclid.Cube.Primitive.SquareGoal 123953:=squareGoal (by decide +kernel) (clearNorm 123953 123953 (by norm_num) (by decide) (by decide) [shape123953o0] (by decide +kernel))
private def curve124001a0 : Chart := ⟨124001,43665424,29585,7800906303565886255,274554288693686016,51515080875515131493884,-3468095749169291236,-122060248448249905,-6504854,148976565184730059582555415141,-81715743,1871484081527140973990005861303,200613,35,1⟩
private def box124001a0 := curve124001a0.asBox
private theorem pass124001a0 : window curve124001a0 box124001a0 qs29 0 2=true := by decide +kernel
private theorem no124001a0 {u v:ℤ} : ¬ Parameters curve124001a0 u v := by
  apply misses (b:=box124001a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass124001a0
private def shape124001o0 : Shape 124001:=primeShape curve124001a0 (by
  constructor
  · change Nat.Prime 124001;norm_num
  · decide +kernel) no124001a0
theorem viaConic124001 : PowerfulEuclid.Cube.Primitive.SquareGoal 124001:=squareGoal (by decide +kernel) (clearNorm 124001 124001 (by norm_num) (by decide) (by decide) [shape124001o0] (by decide +kernel))
private def shape124049o0 : Shape 124049:=badShape 124049 17 24180455 36389432 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape124049o1 : Shape 124049:=badShape 124049 17 27723760 33768007 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic124049 : PowerfulEuclid.Cube.Primitive.SquareGoal 124049:=squareGoal (by decide +kernel) (clearNorm 124049 17 (by norm_num) (by decide) (by decide) [shape124049o0,shape124049o1] (by decide +kernel))
private def curve124097a0 : Chart := ⟨124097,43236097,6460792,12665938845509,2295329295024,79578518945886779,231248690672,41907031181,22211,32270512294436010250,-30958,-44979087821851785391,200496,16,5⟩
private def box124097a0 := curve124097a0.asBox
private theorem pass124097a0 : window curve124097a0 box124097a0 qs29 0 6=true := by decide +kernel
private theorem no124097a0 {u v:ℤ} : ¬ Parameters curve124097a0 u v := by
  apply misses (b:=box124097a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass124097a0
private def shape124097o0 : Shape 124097:=primeShape curve124097a0 (by
  constructor
  · change Nat.Prime 124097;norm_num
  · decide +kernel) no124097a0
theorem viaConic124097 : PowerfulEuclid.Cube.Primitive.SquareGoal 124097:=squareGoal (by decide +kernel) (clearNorm 124097 124097 (by norm_num) (by decide) (by decide) [shape124097o0] (by decide +kernel))
private def ws : Array ℕ:=#[5,3,7,0,3,5,11,3,79,7,3,59,211,3,229,5,3,11,0,3,5,0,3,7,0,3,167,0,3,101,5,3]
private def accepted : List ℕ:=[123713,123953,124001,124049,124097]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7729+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7729 {b : ℕ} (lo : 123665≤b) (hi : b<124177) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7729,by omega⟩
  have eq : 16*(7729+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic123713
  · exact viaConic123953
  · exact viaConic124001
  · exact viaConic124049
  · exact viaConic124097
#print axioms conicRange7729
end PrimeQuartic191889.AllSmall

import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve122209a0 : Chart := ⟨122209,22717655,36181548,1157047829630412791661,1201698786446466329,5505709075330370965492876,63310677432661919911,65753862797733520,250212269,75378503148078211039968947928784,-89501339,-26963014206024865890176645806475,202815,14,8⟩
private def box122209a0 := curve122209a0.asBox
private theorem pass122209a0 : window curve122209a0 box122209a0 qs29 0 9=true := by decide +kernel
private theorem no122209a0 {u v:ℤ} : ¬ Parameters curve122209a0 u v := by
  apply misses (b:=box122209a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass122209a0
private def shape122209o0 : Shape 122209:=primeShape curve122209a0 (by
  constructor
  · change Nat.Prime 122209;norm_num
  · decide +kernel) no122209a0
theorem viaConic122209 : PowerfulEuclid.Cube.Primitive.SquareGoal 122209:=squareGoal (by decide +kernel) (clearNorm 122209 122209 (by norm_num) (by decide) (by decide) [shape122209o0] (by decide +kernel))
private def curve122273a0 : Chart := ⟨122273,35595511,23685964,675825532606411,17162121375,4032040375982617516,-159527580654105,-4051092434,-75981,72315444664439054171576,591859,-563305915474266384529485,202735,22,4⟩
private def box122273a0 := curve122273a0.asBox
private theorem pass122273a0 : window curve122273a0 box122273a0 qs29 0 5=true := by decide +kernel
private theorem no122273a0 {u v:ℤ} : ¬ Parameters curve122273a0 u v := by
  apply misses (b:=box122273a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass122273a0
private def shape122273o0 : Shape 122273:=primeShape curve122273a0 (by
  constructor
  · change Nat.Prime 122273;norm_num
  · decide +kernel) no122273a0
theorem viaConic122273 : PowerfulEuclid.Cube.Primitive.SquareGoal 122273:=squareGoal (by decide +kernel) (clearNorm 122273 122273 (by norm_num) (by decide) (by decide) [shape122273o0] (by decide +kernel))
private def curve122321a0 : Chart := ⟨122321,42330080,6195431,17838827,9149584,88906518632,-8908505,-4569197,-3,133196678083,313,-13896853413326,202676,144,0⟩
private def box122321a0 := curve122321a0.asBox
private theorem pass122321a0 : window curve122321a0 box122321a0 qs29 0 1=true := by decide +kernel
private theorem no122321a0 {u v:ℤ} : ¬ Parameters curve122321a0 u v := by
  apply misses (b:=box122321a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤0 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass122321a0
private def shape122321o0 : Shape 122321:=primeShape curve122321a0 (by
  constructor
  · change Nat.Prime 122321;norm_num
  · decide +kernel) no122321a0
theorem viaConic122321 : PowerfulEuclid.Cube.Primitive.SquareGoal 122321:=squareGoal (by decide +kernel) (clearNorm 122321 122321 (by norm_num) (by decide) (by decide) [shape122321o0] (by decide +kernel))
private def curve122401a0 : Chart := ⟨122401,39195145,17249724,30843091478399811965,21436345739609,193096279847545784348400,1600450524266541611,1112333723140,28431179,284874205900661142962527594659,67528368,676619503178803000229929740947,202576,10,8⟩
private def box122401a0 := curve122401a0.asBox
private theorem pass122401a0 : window curve122401a0 box122401a0 qs29 0 9=true := by decide +kernel
private theorem no122401a0 {u v:ℤ} : ¬ Parameters curve122401a0 u v := by
  apply misses (b:=box122401a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass122401a0
private def shape122401o0 : Shape 122401:=primeShape curve122401a0 (by
  constructor
  · change Nat.Prime 122401;norm_num
  · decide +kernel) no122401a0
theorem viaConic122401 : PowerfulEuclid.Cube.Primitive.SquareGoal 122401:=squareGoal (by decide +kernel) (clearNorm 122401 122401 (by norm_num) (by decide) (by decide) [shape122401o0] (by decide +kernel))
private def curve122449a0 : Chart := ⟨122449,37090575,21453668,17620732,1483623,101552510727,-2903587,-244475,1,-16734069275,-240,4016176626001,202517,49,2⟩
private def box122449a0 := curve122449a0.asBox
private theorem pass122449a0 : window curve122449a0 box122449a0 qs29 0 3=true := by decide +kernel
private theorem no122449a0 {u v:ℤ} : ¬ Parameters curve122449a0 u v := by
  apply misses (b:=box122449a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass122449a0
private def shape122449o0 : Shape 122449:=primeShape curve122449a0 (by
  constructor
  · change Nat.Prime 122449;norm_num
  · decide +kernel) no122449a0
theorem viaConic122449 : PowerfulEuclid.Cube.Primitive.SquareGoal 122449:=squareGoal (by decide +kernel) (clearNorm 122449 122449 (by norm_num) (by decide) (by decide) [shape122449o0] (by decide +kernel))
private def curve122497a0 : Chart := ⟨122497,40974768,12617407,319,16,2007572,-20,-1,0,1,1,-125874,202457,41,1⟩
private def box122497a0 := curve122497a0.asBox
private theorem pass122497a0 : window curve122497a0 box122497a0 qs29 0 2=true := by decide +kernel
private theorem no122497a0 {u v:ℤ} : ¬ Parameters curve122497a0 u v := by
  apply misses (b:=box122497a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass122497a0
private def shape122497o0 : Shape 122497:=primeShape curve122497a0 (by
  constructor
  · change Nat.Prime 122497;norm_num
  · decide +kernel) no122497a0
theorem viaConic122497 : PowerfulEuclid.Cube.Primitive.SquareGoal 122497:=squareGoal (by decide +kernel) (clearNorm 122497 122497 (by norm_num) (by decide) (by decide) [shape122497o0] (by decide +kernel))
private def curve122561a0 : Chart := ⟨122561,36347384,22800895,524165848101,187949044,3159421464944200,36935769320,13243981,-2271,-505595414699271179,8929,1987873825561335252,202378,10,9⟩
private def box122561a0 := curve122561a0.asBox
private theorem pass122561a0 : window curve122561a0 box122561a0 qs29 0 10=true := by decide +kernel
private theorem no122561a0 {u v:ℤ} : ¬ Parameters curve122561a0 u v := by
  apply misses (b:=box122561a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass122561a0
private def shape122561o0 : Shape 122561:=primeShape curve122561a0 (by
  constructor
  · change Nat.Prime 122561;norm_num
  · decide +kernel) no122561a0
theorem viaConic122561 : PowerfulEuclid.Cube.Primitive.SquareGoal 122561:=squareGoal (by decide +kernel) (clearNorm 122561 122561 (by norm_num) (by decide) (by decide) [shape122561o0] (by decide +kernel))
private def curve122609a0 : Chart := ⟨122609,42912452,1303265,1263881,812224,6128843170,-108961,-70023,-8,4227011123,5,-2641881952,202318,13,11⟩
private def box122609a0 := curve122609a0.asBox
private theorem pass122609a0 : window curve122609a0 box122609a0 qs29 0 12=true := by decide +kernel
private theorem no122609a0 {u v:ℤ} : ¬ Parameters curve122609a0 u v := by
  apply misses (b:=box122609a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass122609a0
private def shape122609o0 : Shape 122609:=primeShape curve122609a0 (by
  constructor
  · change Nat.Prime 122609;norm_num
  · decide +kernel) no122609a0
theorem viaConic122609 : PowerfulEuclid.Cube.Primitive.SquareGoal 122609:=squareGoal (by decide +kernel) (clearNorm 122609 122609 (by norm_num) (by decide) (by decide) [shape122609o0] (by decide +kernel))
private def ws : Array ℕ:=#[7,3,13,11,3,0,5,3,179,0,3,5,0,3,7,13,3,0,19,3,0,5,3,0,101,3,5,0,3,43,0,3]
private def accepted : List ℕ:=[122209,122273,122321,122401,122449,122497,122561,122609]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7633+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7633 {b : ℕ} (lo : 122129≤b) (hi : b<122641) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7633,by omega⟩
  have eq : 16*(7633+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic122209
  · exact viaConic122273
  · exact viaConic122321
  · exact viaConic122401
  · exact viaConic122449
  · exact viaConic122497
  · exact viaConic122561
  · exact viaConic122609
#print axioms conicRange7633
end PrimeQuartic191889.AllSmall

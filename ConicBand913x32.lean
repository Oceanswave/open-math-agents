import WiderConicSearch
import MixedConic14977
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve14657a0 : Chart := ⟨14657,1765753,175628,26001828061,6304176,34550821073087,8165158607,1979653,198,2148247454509579,14353,155726240982707007,995163,132,12⟩
private def box14657a0 := curve14657a0.asBox
private theorem pass14657a0 : window curve14657a0 box14657a0 qs29 0 13=true := by decide +kernel
private theorem no14657a0 {u v:ℤ} : ¬ Parameters curve14657a0 u v := by
  apply misses (b:=box14657a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass14657a0
private def shape14657o0 : Shape 14657:=primeShape curve14657a0 (by
  constructor
  · change Nat.Prime 14657;norm_num
  · decide +kernel) no14657a0
theorem viaConic14657 : PowerfulEuclid.Cube.Primitive.SquareGoal 14657:=squareGoal (by decide +kernel) (clearNorm 14657 14657 (by norm_num) (by decide) (by decide) [shape14657o0] (by decide +kernel))
private def curve14737a0 : Chart := ⟨14737,1479527,1005768,56321610315449053536,6599983304457589,68501788271990995510409,-3211510169804014717,-376337135676467,-16700418,65232419753938730580574455937,285304601,-1114409800411103944029262830541,991109,69,33⟩
private def box14737a0 := curve14737a0.asBox
private theorem pass14737a0 : window curve14737a0 box14737a0 qs29 0 34=true := by decide +kernel
private theorem no14737a0 {u v:ℤ} : ¬ Parameters curve14737a0 u v := by
  apply misses (b:=box14737a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤33 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass14737a0
private def shape14737o0 : Shape 14737:=primeShape curve14737a0 (by
  constructor
  · change Nat.Prime 14737;norm_num
  · decide +kernel) no14737a0
theorem viaConic14737 : PowerfulEuclid.Cube.Primitive.SquareGoal 14737:=squareGoal (by decide +kernel) (clearNorm 14737 14737 (by norm_num) (by decide) (by decide) [shape14737o0] (by decide +kernel))
private def curve14753a0 : Chart := ⟨14753,1664881,662704,289880204063370775,176476351556968497,142288606023028344964,43223395854702567,26313998318674312,-1696985,-36003809418135369123291737,7920727,168048830933142666476028480,990303,87,82⟩
private def box14753a0 := curve14753a0.asBox
private theorem pass14753a0 : window curve14753a0 box14753a0 qs29 0 83=true := by decide +kernel
private theorem no14753a0 {u v:ℤ} : ¬ Parameters curve14753a0 u v := by
  apply misses (b:=box14753a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤82 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass14753a0
private def shape14753o0 : Shape 14753:=primeShape curve14753a0 (by
  constructor
  · change Nat.Prime 14753;norm_num
  · decide +kernel) no14753a0
theorem viaConic14753 : PowerfulEuclid.Cube.Primitive.SquareGoal 14753:=squareGoal (by decide +kernel) (clearNorm 14753 14753 (by norm_num) (by decide) (by decide) [shape14753o0] (by decide +kernel))
private def curve14897a0 : Chart := ⟨14897,1678633,698672,2936233634513,1718920192,3803317374836771,1204301862635,705018417,-14257,-22240034975217697033,-58231,-90836745222831010446,983114,124,16⟩
private def box14897a0 := curve14897a0.asBox
private theorem pass14897a0 : window curve14897a0 box14897a0 qs29 0 17=true := by decide +kernel
private theorem no14897a0 {u v:ℤ} : ¬ Parameters curve14897a0 u v := by
  apply misses (b:=box14897a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass14897a0
private def shape14897o0 : Shape 14897:=primeShape curve14897a0 (by
  constructor
  · change Nat.Prime 14897;norm_num
  · decide +kernel) no14897a0
theorem viaConic14897 : PowerfulEuclid.Cube.Primitive.SquareGoal 14897:=squareGoal (by decide +kernel) (clearNorm 14897 14897 (by norm_num) (by decide) (by decide) [shape14897o0] (by decide +kernel))
private def curve14929a0 : Chart := ⟨14929,981433,1537560,56236670850168061,3669566939871219,49558383443781398500,21256210602533593,1387014674140588,2329655,43639019464829317918552271,-3697181,-69255470713044258678401310,981533,117,25⟩
private def box14929a0 := curve14929a0.asBox
private theorem pass14929a0 : window curve14929a0 box14929a0 qs29 0 26=true := by decide +kernel
private theorem no14929a0 {u v:ℤ} : ¬ Parameters curve14929a0 u v := by
  apply misses (b:=box14929a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤25 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass14929a0
private def shape14929o0 : Shape 14929:=primeShape curve14929a0 (by
  constructor
  · change Nat.Prime 14929;norm_num
  · decide +kernel) no14929a0
theorem viaConic14929 : PowerfulEuclid.Cube.Primitive.SquareGoal 14929:=squareGoal (by decide +kernel) (clearNorm 14929 14929 (by norm_num) (by decide) (by decide) [shape14929o0] (by decide +kernel))
private def curve15073a0 : Chart := ⟨15073,1728144,661841,50801495,5474304,63561555156,1806471,194663,25,56505279079,-519,-1173049593680,974492,145,14⟩
private def box15073a0 := curve15073a0.asBox
private theorem pass15073a0 : window curve15073a0 box15073a0 qs29 0 15=true := by decide +kernel
private theorem no15073a0 {u v:ℤ} : ¬ Parameters curve15073a0 u v := by
  apply misses (b:=box15073a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass15073a0
private def shape15073o0 : Shape 15073:=primeShape curve15073a0 (by
  constructor
  · change Nat.Prime 15073;norm_num
  · decide +kernel) no15073a0
theorem viaConic15073 : PowerfulEuclid.Cube.Primitive.SquareGoal 15073:=squareGoal (by decide +kernel) (clearNorm 15073 15073 (by norm_num) (by decide) (by decide) [shape15073o0] (by decide +kernel))
private def ws : Array ℕ:=#[7,3,11,0,3,37,5,3,0,0,3,5,19,3,7,31,3,23,0,3,0,5,3,0,11,3,5,13,3,0,79,3]
private def accepted : List ℕ:=[14657,14737,14753,14897,14929,14977,15073]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(913+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange913 {b : ℕ} (lo : 14609≤b) (hi : b<15121) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-913,by omega⟩
  have eq : 16*(913+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic14657
  · exact viaConic14737
  · exact viaConic14753
  · exact viaConic14897
  · exact viaConic14929
  · exact viaConic14977
  · exact viaConic15073
#print axioms conicRange913
end PrimeQuartic191889.AllSmall

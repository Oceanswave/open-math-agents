import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve59233a0 : Chart := ⟨59233,14356864,1304721,5883610435349642455,12203849993570312,22289015606075207753508,-438995305867105168,-910568930345113,19623966,-32635753023575190677410489037,25109845,-41759076624992847203018104551,349144,15,14⟩
private def box59233a0 := curve59233a0.asBox
private theorem pass59233a0 : window curve59233a0 box59233a0 qs29 0 15=true := by decide +kernel
private theorem no59233a0 {u v:ℤ} : ¬ Parameters curve59233a0 u v := by
  apply misses (b:=box59233a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass59233a0
private def shape59233o0 : Shape 59233:=primeShape curve59233a0 (by
  constructor
  · change Nat.Prime 59233;norm_num
  · decide +kernel) no59233a0
theorem viaConic59233 : PowerfulEuclid.Cube.Primitive.SquareGoal 59233:=squareGoal (by decide +kernel) (clearNorm 59233 59233 (by norm_num) (by decide) (by decide) [shape59233o0] (by decide +kernel))
private def curve59281a0 : Chart := ⟨59281,12613680,7015879,414953343784513,38946626529264,1387804731005419428,160233336776592,15039155650753,-223967,-120023421928460473009237,133010,71279765995457042845413,348932,23,12⟩
private def box59281a0 := curve59281a0.asBox
private theorem pass59281a0 : window curve59281a0 box59281a0 qs29 0 13=true := by decide +kernel
private theorem no59281a0 {u v:ℤ} : ¬ Parameters curve59281a0 u v := by
  apply misses (b:=box59281a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass59281a0
private def shape59281o0 : Shape 59281:=primeShape curve59281a0 (by
  constructor
  · change Nat.Prime 59281;norm_num
  · decide +kernel) no59281a0
theorem viaConic59281 : PowerfulEuclid.Cube.Primitive.SquareGoal 59281:=squareGoal (by decide +kernel) (clearNorm 59281 59281 (by norm_num) (by decide) (by decide) [shape59281o0] (by decide +kernel))
private def curve59377a0 : Chart := ⟨59377,6226092,13060513,241,4,579946,60,1,0,1,1,144362,348509,97,3⟩
private def box59377a0 := curve59377a0.asBox
private theorem pass59377a0 : window curve59377a0 box59377a0 qs29 0 4=true := by decide +kernel
private theorem no59377a0 {u v:ℤ} : ¬ Parameters curve59377a0 u v := by
  apply misses (b:=box59377a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass59377a0
private def shape59377o0 : Shape 59377:=primeShape curve59377a0 (by
  constructor
  · change Nat.Prime 59377;norm_num
  · decide +kernel) no59377a0
theorem viaConic59377 : PowerfulEuclid.Cube.Primitive.SquareGoal 59377:=squareGoal (by decide +kernel) (clearNorm 59377 59377 (by norm_num) (by decide) (by decide) [shape59377o0] (by decide +kernel))
private def curve59393a0 : Chart := ⟨59393,14435201,1065584,15777258393021129779723,6233512761839449394176,53129444196166420741864117,-1804678994578556926511,-713019287857077258845,409164271,-2486574073194763940227446723710724,-4265603561,25922936026126923750848685159507115,348439,45,6⟩
private def box59393a0 := curve59393a0.asBox
private theorem pass59393a0 : window curve59393a0 box59393a0 qs29 0 7=true := by decide +kernel
private theorem no59393a0 {u v:ℤ} : ¬ Parameters curve59393a0 u v := by
  apply misses (b:=box59393a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass59393a0
private def shape59393o0 : Shape 59393:=primeShape curve59393a0 (by
  constructor
  · change Nat.Prime 59393;norm_num
  · decide +kernel) no59393a0
theorem viaConic59393 : PowerfulEuclid.Cube.Primitive.SquareGoal 59393:=squareGoal (by decide +kernel) (clearNorm 59393 59393 (by norm_num) (by decide) (by decide) [shape59393o0] (by decide +kernel))
private def curve59441a0 : Chart := ⟨59441,13662335,4833164,183497843077360488,75037931924277371,500003797796120706181,-15373164317454371,-6286561401310530,-1452221,60832872085055496266465160,6911163,-289505450436241039582427299,348228,27,14⟩
private def box59441a0 := curve59441a0.asBox
private theorem pass59441a0 : window curve59441a0 box59441a0 qs29 0 15=true := by decide +kernel
private theorem no59441a0 {u v:ℤ} : ¬ Parameters curve59441a0 u v := by
  apply misses (b:=box59441a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass59441a0
private def shape59441o0 : Shape 59441:=primeShape curve59441a0 (by
  constructor
  · change Nat.Prime 59441;norm_num
  · decide +kernel) no59441a0
theorem viaConic59441 : PowerfulEuclid.Cube.Primitive.SquareGoal 59441:=squareGoal (by decide +kernel) (clearNorm 59441 59441 (by norm_num) (by decide) (by decide) [shape59441o0] (by decide +kernel))
private def curve59473a0 : Chart := ⟨59473,9025721,11353176,55872664012896010345,134166091343689,167856830938842244083468,10650003969767126776,25573675976657,-14234345,-455435519032055447804755393696,297873291,9530616048182862698078570848903,348087,54,5⟩
private def box59473a0 := curve59473a0.asBox
private theorem pass59473a0 : window curve59473a0 box59473a0 qs29 0 6=true := by decide +kernel
private theorem no59473a0 {u v:ℤ} : ¬ Parameters curve59473a0 u v := by
  apply misses (b:=box59473a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass59473a0
private def shape59473o0 : Shape 59473:=primeShape curve59473a0 (by
  constructor
  · change Nat.Prime 59473;norm_num
  · decide +kernel) no59473a0
theorem viaConic59473 : PowerfulEuclid.Cube.Primitive.SquareGoal 59473:=squareGoal (by decide +kernel) (clearNorm 59473 59473 (by norm_num) (by decide) (by decide) [shape59473o0] (by decide +kernel))
private def curve59617a0 : Chart := ⟨59617,14467492,1606743,29980421383,9122,114033996061668,-9008587482,-2741,1367,-46840532716650288,3005,-102966935489052023,347456,15,13⟩
private def box59617a0 := curve59617a0.asBox
private theorem pass59617a0 : window curve59617a0 box59617a0 qs29 0 14=true := by decide +kernel
private theorem no59617a0 {u v:ℤ} : ¬ Parameters curve59617a0 u v := by
  apply misses (b:=box59617a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass59617a0
private def shape59617o0 : Shape 59617:=primeShape curve59617a0 (by
  constructor
  · change Nat.Prime 59617;norm_num
  · decide +kernel) no59617a0
theorem viaConic59617 : PowerfulEuclid.Cube.Primitive.SquareGoal 59617:=squareGoal (by decide +kernel) (clearNorm 59617 59617 (by norm_num) (by decide) (by decide) [shape59617o0] (by decide +kernel))
private def ws : Array ℕ:=#[149,3,5,53,3,0,179,3,0,7,3,79,5,3,0,0,3,5,0,3,0,19,3,7,29,3,71,5,3,0,7,3]
private def accepted : List ℕ:=[59233,59281,59377,59393,59441,59473,59617]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3697+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3697 {b : ℕ} (lo : 59153≤b) (hi : b<59665) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3697,by omega⟩
  have eq : 16*(3697+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic59233
  · exact viaConic59281
  · exact viaConic59377
  · exact viaConic59393
  · exact viaConic59441
  · exact viaConic59473
  · exact viaConic59617
#print axioms conicRange3697
end PrimeQuartic191889.AllSmall

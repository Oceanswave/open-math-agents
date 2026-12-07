import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve140177a0 : Chart := ⟨140177,52305932,4302353,774779863,52305932,5559369607862,76578363,5169859,-14,-7692745022141,513,281884156882738,182987,12,4⟩
private def box140177a0 := curve140177a0.asBox
private theorem pass140177a0 : window curve140177a0 box140177a0 qs29 0 5=true := by decide +kernel
private theorem no140177a0 {u v:ℤ} : ¬ Parameters curve140177a0 u v := by
  apply misses (b:=box140177a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass140177a0
private def shape140177o0 : Shape 140177:=primeShape curve140177a0 (by
  constructor
  · change Nat.Prime 140177;norm_num
  · decide +kernel) no140177a0
theorem viaConic140177 : PowerfulEuclid.Cube.Primitive.SquareGoal 140177:=squareGoal (by decide +kernel) (clearNorm 140177 140177 (by norm_num) (by decide) (by decide) [shape140177o0] (by decide +kernel))
private def curve140321a0 : Chart := ⟨140321,38096300,36215881,3249,100,19448150,1592,49,0,1,1,9529532,182846,15,5⟩
private def box140321a0 := curve140321a0.asBox
private theorem pass140321a0 : window curve140321a0 box140321a0 qs29 0 6=true := by decide +kernel
private theorem no140321a0 {u v:ℤ} : ¬ Parameters curve140321a0 u v := by
  apply misses (b:=box140321a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass140321a0
private def shape140321o0 : Shape 140321:=primeShape curve140321a0 (by
  constructor
  · change Nat.Prime 140321;norm_num
  · decide +kernel) no140321a0
theorem viaConic140321 : PowerfulEuclid.Cube.Primitive.SquareGoal 140321:=squareGoal (by decide +kernel) (clearNorm 140321 140321 (by norm_num) (by decide) (by decide) [shape140321o0] (by decide +kernel))
private def curve140401a0 : Chart := ⟨140401,43126551,30128840,2516154668332520798000,1156284962877584007,16518483689699661923453499,8709647573933824857,4002470376106469,-497337759,-28437070871715392572392102258101,-381933029,-21838391349493192836576515379992,182768,10,8⟩
private def box140401a0 := curve140401a0.asBox
private theorem pass140401a0 : window curve140401a0 box140401a0 qs29 0 9=true := by decide +kernel
private theorem no140401a0 {u v:ℤ} : ¬ Parameters curve140401a0 u v := by
  apply misses (b:=box140401a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass140401a0
private def shape140401o0 : Shape 140401:=primeShape curve140401a0 (by
  constructor
  · change Nat.Prime 140401;norm_num
  · decide +kernel) no140401a0
theorem viaConic140401 : PowerfulEuclid.Cube.Primitive.SquareGoal 140401:=squareGoal (by decide +kernel) (clearNorm 140401 140401 (by norm_num) (by decide) (by decide) [shape140401o0] (by decide +kernel))
private def curve140417a0 : Chart := ⟨140417,39578812,34671463,40568540141143,5794713785862,217964928683473888,18666901370900,2666335794607,-43289,-4341572184433582899302,25248,2532190961042738364055,182752,13,7⟩
private def box140417a0 := curve140417a0.asBox
private theorem pass140417a0 : window curve140417a0 box140417a0 qs29 0 8=true := by decide +kernel
private theorem no140417a0 {u v:ℤ} : ¬ Parameters curve140417a0 u v := by
  apply misses (b:=box140417a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass140417a0
private def shape140417o0 : Shape 140417:=primeShape curve140417a0 (by
  constructor
  · change Nat.Prime 140417;norm_num
  · decide +kernel) no140417a0
theorem viaConic140417 : PowerfulEuclid.Cube.Primitive.SquareGoal 140417:=squareGoal (by decide +kernel) (clearNorm 140417 140417 (by norm_num) (by decide) (by decide) [shape140417o0] (by decide +kernel))
private def curve140449a0 : Chart := ⟨140449,51819768,9230255,3387737331,397559396,23699575004820,648905242,76150643,-115,-522047416723698,-1672,-7590115484887157,182721,22,2⟩
private def box140449a0 := curve140449a0.asBox
private theorem pass140449a0 : window curve140449a0 box140449a0 qs29 0 3=true := by decide +kernel
private theorem no140449a0 {u v:ℤ} : ¬ Parameters curve140449a0 u v := by
  apply misses (b:=box140449a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass140449a0
private def shape140449o0 : Shape 140449:=primeShape curve140449a0 (by
  constructor
  · change Nat.Prime 140449;norm_num
  · decide +kernel) no140449a0
theorem viaConic140449 : PowerfulEuclid.Cube.Primitive.SquareGoal 140449:=squareGoal (by decide +kernel) (clearNorm 140449 140449 (by norm_num) (by decide) (by decide) [shape140449o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,5,127,3,167,11,3,7,0,3,149,5,3,13,7,3,5,0,3,19,23,3,0,0,3,0,5,3,7,227,3,5]
private def accepted : List ℕ:=[140177,140321,140401,140417,140449]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8753+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8753 {b : ℕ} (lo : 140049≤b) (hi : b<140561) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8753,by omega⟩
  have eq : 16*(8753+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic140177
  · exact viaConic140321
  · exact viaConic140401
  · exact viaConic140417
  · exact viaConic140449
#print axioms conicRange8753
end PrimeQuartic191889.AllSmall

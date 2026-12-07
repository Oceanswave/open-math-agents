import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve75553a0 : Chart := ⟨75553,19507761,7122016,70643447119149475385,147550192981564464,311776392035654752935183,-9972922011037979369,-20830050448088359,115057758,-5064186300270651406270755106309,50221697,-2210472673418020824969957809453,290897,14,12⟩
private def box75553a0 := curve75553a0.asBox
private theorem pass75553a0 : window curve75553a0 box75553a0 qs29 0 13=true := by decide +kernel
private theorem no75553a0 {u v:ℤ} : ¬ Parameters curve75553a0 u v := by
  apply misses (b:=box75553a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass75553a0
private def shape75553o0 : Shape 75553:=primeShape curve75553a0 (by
  constructor
  · change Nat.Prime 75553;norm_num
  · decide +kernel) no75553a0
theorem viaConic75553 : PowerfulEuclid.Cube.Primitive.SquareGoal 75553:=squareGoal (by decide +kernel) (clearNorm 75553 75553 (by norm_num) (by decide) (by decide) [shape75553o0] (by decide +kernel))
private def curve75617a0 : Chart := ⟨75617,20789912,390287,64834668281367,1642170078692,295384384065421508,11895789261142,301303449295,28103,1523092164973788199380,-263719,-14292721156272371282507,290712,34,3⟩
private def box75617a0 := curve75617a0.asBox
private theorem pass75617a0 : window curve75617a0 box75617a0 qs29 0 4=true := by decide +kernel
private theorem no75617a0 {u v:ℤ} : ¬ Parameters curve75617a0 u v := by
  apply misses (b:=box75617a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass75617a0
private def shape75617o0 : Shape 75617:=primeShape curve75617a0 (by
  constructor
  · change Nat.Prime 75617;norm_num
  · decide +kernel) no75617a0
theorem viaConic75617 : PowerfulEuclid.Cube.Primitive.SquareGoal 75617:=squareGoal (by decide +kernel) (clearNorm 75617 75617 (by norm_num) (by decide) (by decide) [shape75617o0] (by decide +kernel))
private def curve75793a0 : Chart := ⟨75793,16057756,13324689,4766771136855065179,94839647689883250,18779616539198670524864,590213992756044521,11742893780202169,8039600,18694177509942769893918696749,54575851,126903160151025875448752748879,290206,42,4⟩
private def box75793a0 := curve75793a0.asBox
private theorem pass75793a0 : window curve75793a0 box75793a0 qs29 0 5=true := by decide +kernel
private theorem no75793a0 {u v:ℤ} : ¬ Parameters curve75793a0 u v := by
  apply misses (b:=box75793a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass75793a0
private def shape75793o0 : Shape 75793:=primeShape curve75793a0 (by
  constructor
  · change Nat.Prime 75793;norm_num
  · decide +kernel) no75793a0
theorem viaConic75793 : PowerfulEuclid.Cube.Primitive.SquareGoal 75793:=squareGoal (by decide +kernel) (clearNorm 75793 75793 (by norm_num) (by decide) (by decide) [shape75793o0] (by decide +kernel))
private def curve75937a0 : Chart := ⟨75937,13456872,16024913,307133469549853,949358958282,1122516169037603682,34396965380958,106322073169,-68741,-8641744752537082654578,-294562,-37030733009365999052935,289793,19,11⟩
private def box75937a0 := curve75937a0.asBox
private theorem pass75937a0 : window curve75937a0 box75937a0 qs29 0 12=true := by decide +kernel
private theorem no75937a0 {u v:ℤ} : ¬ Parameters curve75937a0 u v := by
  apply misses (b:=box75937a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass75937a0
private def shape75937o0 : Shape 75937:=primeShape curve75937a0 (by
  constructor
  · change Nat.Prime 75937;norm_num
  · decide +kernel) no75937a0
theorem viaConic75937 : PowerfulEuclid.Cube.Primitive.SquareGoal 75937:=squareGoal (by decide +kernel) (clearNorm 75937 75937 (by norm_num) (by decide) (by decide) [shape75937o0] (by decide +kernel))
private def curve76001a0 : Chart := ⟨76001,14017705,15572324,995482118245060871,52937365472184960,3494392768277354221915,-126885417687720720,-6747463973604169,8998691,-4008014716050444912860256922,-7213031,3212682199591924727746883613,289610,18,12⟩
private def box76001a0 := curve76001a0.asBox
private theorem pass76001a0 : window curve76001a0 box76001a0 qs29 0 13=true := by decide +kernel
private theorem no76001a0 {u v:ℤ} : ¬ Parameters curve76001a0 u v := by
  apply misses (b:=box76001a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass76001a0
private def shape76001o0 : Shape 76001:=primeShape curve76001a0 (by
  constructor
  · change Nat.Prime 76001;norm_num
  · decide +kernel) no76001a0
theorem viaConic76001 : PowerfulEuclid.Cube.Primitive.SquareGoal 76001:=squareGoal (by decide +kernel) (clearNorm 76001 76001 (by norm_num) (by decide) (by decide) [shape76001o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,0,13,3,19,0,3,7,5,3,59,11,3,5,7,3,0,43,3,149,31,3,11,5,3,0,151,3,5,0,3,139]
private def accepted : List ℕ:=[75553,75617,75793,75937,76001]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4721+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4721 {b : ℕ} (lo : 75537≤b) (hi : b<76049) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4721,by omega⟩
  have eq : 16*(4721+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic75553
  · exact viaConic75617
  · exact viaConic75793
  · exact viaConic75937
  · exact viaConic76001
#print axioms conicRange4721
end PrimeQuartic191889.AllSmall

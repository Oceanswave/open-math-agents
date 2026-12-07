import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve129313a0 : Chart := ⟨129313,28351351,36858564,12783533608340,241804367,68065512173564661,-758962499763,-14356003,-33657,136010338033268389376,-23812,96225990707674091209,194400,10,10⟩
private def box129313a0 := curve129313a0.asBox
private theorem pass129313a0 : window curve129313a0 box129313a0 qs29 0 11=true := by decide +kernel
private theorem no129313a0 {u v:ℤ} : ¬ Parameters curve129313a0 u v := by
  apply misses (b:=box129313a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass129313a0
private def shape129313o0 : Shape 129313:=primeShape curve129313a0 (by
  constructor
  · change Nat.Prime 129313;norm_num
  · decide +kernel) no129313a0
theorem viaConic129313 : PowerfulEuclid.Cube.Primitive.SquareGoal 129313:=squareGoal (by decide +kernel) (clearNorm 129313 129313 (by norm_num) (by decide) (by decide) [shape129313o0] (by decide +kernel))
private def curve129361a0 : Chart := ⟨129361,36118215,29329784,6452743211,11025387,38726073588252,885226767,1512530,279,1482237595429387,1372,7288996347416197,194346,17,5⟩
private def box129361a0 := curve129361a0.asBox
private theorem pass129361a0 : window curve129361a0 box129361a0 qs29 0 6=true := by decide +kernel
private theorem no129361a0 {u v:ℤ} : ¬ Parameters curve129361a0 u v := by
  apply misses (b:=box129361a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass129361a0
private def shape129361o0 : Shape 129361:=primeShape curve129361a0 (by
  constructor
  · change Nat.Prime 129361;norm_num
  · decide +kernel) no129361a0
theorem viaConic129361 : PowerfulEuclid.Cube.Primitive.SquareGoal 129361:=squareGoal (by decide +kernel) (clearNorm 129361 129361 (by norm_num) (by decide) (by decide) [shape129361o0] (by decide +kernel))
private def curve129457a0 : Chart := ⟨129457,45647927,9265608,52945034967,12119452073,330701615948692,-17879640695,-4092762402,1413,-157801826794689871,1039,-116034039660072736,194238,16,5⟩
private def box129457a0 := curve129457a0.asBox
private theorem pass129457a0 : window curve129457a0 box129457a0 qs29 0 6=true := by decide +kernel
private theorem no129457a0 {u v:ℤ} : ¬ Parameters curve129457a0 u v := by
  apply misses (b:=box129457a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass129457a0
private def shape129457o0 : Shape 129457:=primeShape curve129457a0 (by
  constructor
  · change Nat.Prime 129457;norm_num
  · decide +kernel) no129457a0
theorem viaConic129457 : PowerfulEuclid.Cube.Primitive.SquareGoal 129457:=squareGoal (by decide +kernel) (clearNorm 129457 129457 (by norm_num) (by decide) (by decide) [shape129457o0] (by decide +kernel))
private def curve129553a0 : Chart := ⟨129553,33930036,31986991,6117274550065423,2143683619782250,16578697764747332788,356006892806940,124755908598487,155466,149998277905994094809189,-847343,-817542040032539296552961,194130,22,9⟩
private def box129553a0 := curve129553a0.asBox
private theorem pass129553a0 : window curve129553a0 box129553a0 qs29 0 10=true := by decide +kernel
private theorem no129553a0 {u v:ℤ} : ¬ Parameters curve129553a0 u v := by
  apply misses (b:=box129553a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass129553a0
private def shape129553o0 : Shape 129553:=primeShape curve129553a0 (by
  constructor
  · change Nat.Prime 129553;norm_num
  · decide +kernel) no129553a0
theorem viaConic129553 : PowerfulEuclid.Cube.Primitive.SquareGoal 129553:=squareGoal (by decide +kernel) (clearNorm 129553 129553 (by norm_num) (by decide) (by decide) [shape129553o0] (by decide +kernel))
private def curve129793a0 : Chart := ⟨129793,38497121,26542296,1378106168162684821,29723250458000000,8420473888420361841531,-412929142551541685,-8906132639860419,-2214403,5587094954893758167211669436,-31174291,78654934972762361317376846759,193860,23,3⟩
private def box129793a0 := curve129793a0.asBox
private theorem pass129793a0 : window curve129793a0 box129793a0 qs29 0 4=true := by decide +kernel
private theorem no129793a0 {u v:ℤ} : ¬ Parameters curve129793a0 u v := by
  apply misses (b:=box129793a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass129793a0
private def shape129793o0 : Shape 129793:=primeShape curve129793a0 (by
  constructor
  · change Nat.Prime 129793;norm_num
  · decide +kernel) no129793a0
theorem viaConic129793 : PowerfulEuclid.Cube.Primitive.SquareGoal 129793:=squareGoal (by decide +kernel) (clearNorm 129793 129793 (by norm_num) (by decide) (by decide) [shape129793o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,0,23,3,0,67,3,7,5,3,0,43,3,5,7,3,0,11,3,29,227,3,13,5,3,23,19,3,5,17,3,0]
private def accepted : List ℕ:=[129313,129361,129457,129553,129793]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8081+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8081 {b : ℕ} (lo : 129297≤b) (hi : b<129809) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8081,by omega⟩
  have eq : 16*(8081+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic129313
  · exact viaConic129361
  · exact viaConic129457
  · exact viaConic129553
  · exact viaConic129793
#print axioms conicRange8081
end PrimeQuartic191889.AllSmall

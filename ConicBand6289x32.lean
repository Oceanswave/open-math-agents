import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve100673a0 : Chart := ⟨100673,15142556,28125241,9552864816093520774,89982611268554875,36515648729003285520484,-2404163443544416419,-22645866840078776,-12939889,118915900439102802072225835473,-17587517,161626998542493524959364574860,234554,32,5⟩
private def box100673a0 := curve100673a0.asBox
private theorem pass100673a0 : window curve100673a0 box100673a0 qs29 0 6=true := by decide +kernel
private theorem no100673a0 {u v:ℤ} : ¬ Parameters curve100673a0 u v := by
  apply misses (b:=box100673a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass100673a0
private def shape100673o0 : Shape 100673:=primeShape curve100673a0 (by
  constructor
  · change Nat.Prime 100673;norm_num
  · decide +kernel) no100673a0
theorem viaConic100673 : PowerfulEuclid.Cube.Primitive.SquareGoal 100673:=squareGoal (by decide +kernel) (clearNorm 100673 100673 (by norm_num) (by decide) (by decide) [shape100673o0] (by decide +kernel))
private def curve100769a0 : Chart := ⟨100769,21286865,23877128,184635266464799811991,167356554215945216,850997588147220462236017,-91445816461151372243,-82888047518916057,-86145863,36308803662495731310787628569854,-86645601,36519433497670617094609776685385,234386,20,7⟩
private def box100769a0 := curve100769a0.asBox
private theorem pass100769a0 : window curve100769a0 box100769a0 qs29 0 8=true := by decide +kernel
private theorem no100769a0 {u v:ℤ} : ¬ Parameters curve100769a0 u v := by
  apply misses (b:=box100769a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass100769a0
private def shape100769o0 : Shape 100769:=primeShape curve100769a0 (by
  constructor
  · change Nat.Prime 100769;norm_num
  · decide +kernel) no100769a0
theorem viaConic100769 : PowerfulEuclid.Cube.Primitive.SquareGoal 100769:=squareGoal (by decide +kernel) (clearNorm 100769 100769 (by norm_num) (by decide) (by decide) [shape100769o0] (by decide +kernel))
private def curve100801a0 : Chart := ⟨100801,22478175,22780576,9878624,899127,42080042727,3338745,303884,1,14222075084,-184,-2616861815455,234330,63,2⟩
private def box100801a0 := curve100801a0.asBox
private theorem pass100801a0 : window curve100801a0 box100801a0 qs29 0 3=true := by decide +kernel
private theorem no100801a0 {u v:ℤ} : ¬ Parameters curve100801a0 u v := by
  apply misses (b:=box100801a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass100801a0
private def shape100801o0 : Shape 100801:=primeShape curve100801a0 (by
  constructor
  · change Nat.Prime 100801;norm_num
  · decide +kernel) no100801a0
theorem viaConic100801 : PowerfulEuclid.Cube.Primitive.SquareGoal 100801:=squareGoal (by decide +kernel) (clearNorm 100801 100801 (by norm_num) (by decide) (by decide) [shape100801o0] (by decide +kernel))
private def curve100913a0 : Chart := ⟨100913,20286776,24821111,2728705388219,5396930500,12260517707436356,708349025675,1400997879,-5885,-18730351539908144419,32644,103896957632754709671,234135,31,4⟩
private def box100913a0 := curve100913a0.asBox
private theorem pass100913a0 : window curve100913a0 box100913a0 qs29 0 5=true := by decide +kernel
private theorem no100913a0 {u v:ℤ} : ¬ Parameters curve100913a0 u v := by
  apply misses (b:=box100913a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass100913a0
private def shape100913o0 : Shape 100913:=primeShape curve100913a0 (by
  constructor
  · change Nat.Prime 100913;norm_num
  · decide +kernel) no100913a0
theorem viaConic100913 : PowerfulEuclid.Cube.Primitive.SquareGoal 100913:=squareGoal (by decide +kernel) (clearNorm 100913 100913 (by norm_num) (by decide) (by decide) [shape100913o0] (by decide +kernel))
private def curve101009a0 : Chart := ⟨101009,28605400,14570777,110761686380191,116301204,592397667178459288,25699918507344,26985247,-34711,-4771145402295053784748,263590,36231345008526208611729,233969,27,4⟩
private def box101009a0 := curve101009a0.asBox
private theorem pass101009a0 : window curve101009a0 box101009a0 qs29 0 5=true := by decide +kernel
private theorem no101009a0 {u v:ℤ} : ¬ Parameters curve101009a0 u v := by
  apply misses (b:=box101009a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass101009a0
private def shape101009o0 : Shape 101009:=primeShape curve101009a0 (by
  constructor
  · change Nat.Prime 101009;norm_num
  · decide +kernel) no101009a0
theorem viaConic101009 : PowerfulEuclid.Cube.Primitive.SquareGoal 101009:=squareGoal (by decide +kernel) (clearNorm 101009 101009 (by norm_num) (by decide) (by decide) [shape101009o0] (by decide +kernel))
private def curve101089a0 : Chart := ⟨101089,30983913,8545420,10878724701,2053225511,56164697576820,-2080763567,-392718536,356,-3824354751737513,1989,-21366970789904251,233830,36,3⟩
private def box101089a0 := curve101089a0.asBox
private theorem pass101089a0 : window curve101089a0 box101089a0 qs29 0 4=true := by decide +kernel
private theorem no101089a0 {u v:ℤ} : ¬ Parameters curve101089a0 u v := by
  apply misses (b:=box101089a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass101089a0
private def shape101089o0 : Shape 101089:=primeShape curve101089a0 (by
  constructor
  · change Nat.Prime 101089;norm_num
  · decide +kernel) no101089a0
theorem viaConic101089 : PowerfulEuclid.Cube.Primitive.SquareGoal 101089:=squareGoal (by decide +kernel) (clearNorm 101089 101089 (by norm_num) (by decide) (by decide) [shape101089o0] (by decide +kernel))
private def ws : Array ℕ:=#[5,3,31,0,3,5,47,3,53,0,3,0,181,3,7,5,3,163,0,3,5,7,3,23,0,3,79,11,3,0,5,3]
private def accepted : List ℕ:=[100673,100769,100801,100913,101009,101089]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6289+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6289 {b : ℕ} (lo : 100625≤b) (hi : b<101137) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6289,by omega⟩
  have eq : 16*(6289+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic100673
  · exact viaConic100769
  · exact viaConic100801
  · exact viaConic100913
  · exact viaConic101009
  · exact viaConic101089
#print axioms conicRange6289
end PrimeQuartic191889.AllSmall

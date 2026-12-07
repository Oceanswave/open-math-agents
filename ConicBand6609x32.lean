import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve105761a0 : Chart := ⟨105761,28462345,19309916,471575162150891495270321,191102956059233982960,2515166800366698716636685395,118091235247800443316529,47855752278403597121,-6860202780,-4320862911468862105169820507417393311,-3345913331,-2107406046225814116399694303882521773,226039,13,8⟩
private def box105761a0 := curve105761a0.asBox
private theorem pass105761a0 : window curve105761a0 box105761a0 qs29 0 9=true := by decide +kernel
private theorem no105761a0 {u v:ℤ} : ¬ Parameters curve105761a0 u v := by
  apply misses (b:=box105761a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass105761a0
private def shape105761o0 : Shape 105761:=primeShape curve105761a0 (by
  constructor
  · change Nat.Prime 105761;norm_num
  · decide +kernel) no105761a0
theorem viaConic105761 : PowerfulEuclid.Cube.Primitive.SquareGoal 105761:=squareGoal (by decide +kernel) (clearNorm 105761 105761 (by norm_num) (by decide) (by decide) [shape105761o0] (by decide +kernel))
private def curve105953a0 : Chart := ⟨105953,18234281,29273596,13764429027442038033,108485088875774000,58026016105339467363997,-6222781814184859328,-49045190092556303,32845017,-861625648206894859402500598613,-15673781,411171402772539673713689514456,225732,14,10⟩
private def box105953a0 := curve105953a0.asBox
private theorem pass105953a0 : window curve105953a0 box105953a0 qs29 0 11=true := by decide +kernel
private theorem no105953a0 {u v:ℤ} : ¬ Parameters curve105953a0 u v := by
  apply misses (b:=box105953a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass105953a0
private def shape105953o0 : Shape 105953:=primeShape curve105953a0 (by
  constructor
  · change Nat.Prime 105953;norm_num
  · decide +kernel) no105953a0
theorem viaConic105953 : PowerfulEuclid.Cube.Primitive.SquareGoal 105953:=squareGoal (by decide +kernel) (clearNorm 105953 105953 (by norm_num) (by decide) (by decide) [shape105953o0] (by decide +kernel))
private def curve106033a0 : Chart := ⟨106033,32763456,10894249,1139140775653139,2173052600928,6516221046086124384,111102187565475,211941230459,-3107,-1974614282005285469221,535245,340168143344679440287478,225604,12,8⟩
private def box106033a0 := curve106033a0.asBox
private theorem pass106033a0 : window curve106033a0 box106033a0 qs29 0 9=true := by decide +kernel
private theorem no106033a0 {u v:ℤ} : ¬ Parameters curve106033a0 u v := by
  apply misses (b:=box106033a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass106033a0
private def shape106033o0 : Shape 106033:=primeShape curve106033a0 (by
  constructor
  · change Nat.Prime 106033;norm_num
  · decide +kernel) no106033a0
theorem viaConic106033 : PowerfulEuclid.Cube.Primitive.SquareGoal 106033:=squareGoal (by decide +kernel) (clearNorm 106033 106033 (by norm_num) (by decide) (by decide) [shape106033o0] (by decide +kernel))
private def curve106129a0 : Chart := ⟨106129,32241617,12483900,1548731869537899184010870229,44913978675343443023825329,8690914535994160792435888339040,355128671920733345060942147,10298904485261213990381316,181732517423,362165956044278768047958284586755093527085,769708362175,1533914617016716768057801676700178540378638,225451,21,4⟩
private def box106129a0 := curve106129a0.asBox
private theorem pass106129a0 : window curve106129a0 box106129a0 qs29 0 5=true := by decide +kernel
private theorem no106129a0 {u v:ℤ} : ¬ Parameters curve106129a0 u v := by
  apply misses (b:=box106129a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass106129a0
private def shape106129o0 : Shape 106129:=primeShape curve106129a0 (by
  constructor
  · change Nat.Prime 106129;norm_num
  · decide +kernel) no106129a0
theorem viaConic106129 : PowerfulEuclid.Cube.Primitive.SquareGoal 106129:=squareGoal (by decide +kernel) (clearNorm 106129 106129 (by norm_num) (by decide) (by decide) [shape106129o0] (by decide +kernel))
private def shape106177o0 : Shape 106177:=badShape 106177 89 10493208 32967937 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape106177o1 : Shape 106177:=badShape 106177 89 17135272 30056193 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic106177 : PowerfulEuclid.Cube.Primitive.SquareGoal 106177:=squareGoal (by decide +kernel) (clearNorm 106177 89 (by norm_num) (by decide) (by decide) [shape106177o0,shape106177o1] (by decide +kernel))
private def ws : Array ℕ:=#[5,0,3,67,11,3,53,37,3,7,5,3,13,0,3,5,7,3,0,173,3,43,79,3,0,5,3,0,103,3,5,131]
private def accepted : List ℕ:=[105761,105953,106033,106129,106177]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6609+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6609 {b : ℕ} (lo : 105745≤b) (hi : b<106257) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6609,by omega⟩
  have eq : 16*(6609+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic105761
  · exact viaConic105953
  · exact viaConic106033
  · exact viaConic106129
  · exact viaConic106177
#print axioms conicRange6609
end PrimeQuartic191889.AllSmall

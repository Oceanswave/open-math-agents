import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve124721a0 : Chart := ⟨124721,34817281,26978380,511225278267668269,107246674019631375,2395992355949583096104,167557515113203592,35150817001416829,-1142946,-897558432335074778922336563,-9001567,-7068953708293429499276081607,199743,13,8⟩
private def box124721a0 := curve124721a0.asBox
private theorem pass124721a0 : window curve124721a0 box124721a0 qs29 0 9=true := by decide +kernel
private theorem no124721a0 {u v:ℤ} : ¬ Parameters curve124721a0 u v := by
  apply misses (b:=box124721a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass124721a0
private def shape124721o0 : Shape 124721:=primeShape curve124721a0 (by
  constructor
  · change Nat.Prime 124721;norm_num
  · decide +kernel) no124721a0
theorem viaConic124721 : PowerfulEuclid.Cube.Primitive.SquareGoal 124721:=squareGoal (by decide +kernel) (clearNorm 124721 124721 (by norm_num) (by decide) (by decide) [shape124721o0] (by decide +kernel))
private def curve124753a0 : Chart := ⟨124753,43834481,4484196,36930897879069627599,3496877942900421875,241021254689531914954284,-11819977552569952891,-1119198859570246976,19368295,-1494078855061398045047699815446,-129224124,9968406162351003461409563767279,199705,19,3⟩
private def box124753a0 := curve124753a0.asBox
private theorem pass124753a0 : window curve124753a0 box124753a0 qs29 0 4=true := by decide +kernel
private theorem no124753a0 {u v:ℤ} : ¬ Parameters curve124753a0 u v := by
  apply misses (b:=box124753a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass124753a0
private def shape124753o0 : Shape 124753:=primeShape curve124753a0 (by
  constructor
  · change Nat.Prime 124753;norm_num
  · decide +kernel) no124753a0
theorem viaConic124753 : PowerfulEuclid.Cube.Primitive.SquareGoal 124753:=squareGoal (by decide +kernel) (clearNorm 124753 124753 (by norm_num) (by decide) (by decide) [shape124753o0] (by decide +kernel))
private def curve124769a0 : Chart := ⟨124769,36302672,24988655,185426029288071,3176595301064,1103804253269397880,-73399700826578,-1257434814521,-5735,2505815416156759497337,-453283,198054669447564850083942,199686,27,3⟩
private def box124769a0 := curve124769a0.asBox
private theorem pass124769a0 : window curve124769a0 box124769a0 qs29 0 4=true := by decide +kernel
private theorem no124769a0 {u v:ℤ} : ¬ Parameters curve124769a0 u v := by
  apply misses (b:=box124769a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass124769a0
private def shape124769o0 : Shape 124769:=primeShape curve124769a0 (by
  constructor
  · change Nat.Prime 124769;norm_num
  · decide +kernel) no124769a0
theorem viaConic124769 : PowerfulEuclid.Cube.Primitive.SquareGoal 124769:=squareGoal (by decide +kernel) (clearNorm 124769 124769 (by norm_num) (by decide) (by decide) [shape124769o0] (by decide +kernel))
private def curve124897a0 : Chart := ⟨124897,33936632,28224207,790051004693126458,74752581295773403,4202285156283591198918,368132733520821819,34831766464039201,5581957,10930028937148508021547078672,-7660631,-15000280100118455257468342883,199532,12,8⟩
private def box124897a0 := curve124897a0.asBox
private theorem pass124897a0 : window curve124897a0 box124897a0 qs29 0 9=true := by decide +kernel
private theorem no124897a0 {u v:ℤ} : ¬ Parameters curve124897a0 u v := by
  apply misses (b:=box124897a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass124897a0
private def shape124897o0 : Shape 124897:=primeShape curve124897a0 (by
  constructor
  · change Nat.Prime 124897;norm_num
  · decide +kernel) no124897a0
theorem viaConic124897 : PowerfulEuclid.Cube.Primitive.SquareGoal 124897:=squareGoal (by decide +kernel) (clearNorm 124897 124897 (by norm_num) (by decide) (by decide) [shape124897o0] (by decide +kernel))
private def curve125009a0 : Chart := ⟨125009,43563377,7468540,6992297776860395900980280077610553254633275008263,3451711230228171725995582431190381199819205392576,35360580885551621642331178605833746140811910604065489,-131952064139395134681493578204958032265013202750,-65137446398377500982640178210259961698434921673,-9309817065236811728029,6212362812803099181675064579181868457496279117527553275808059533080593785,-38916402991674911367996,25968589184882209056912161487450022689942671720356480278360474556443421271,199398,21,5⟩
private def box125009a0 := curve125009a0.asBox
private theorem pass125009a0 : window curve125009a0 box125009a0 qs29 0 6=true := by decide +kernel
private theorem no125009a0 {u v:ℤ} : ¬ Parameters curve125009a0 u v := by
  apply misses (b:=box125009a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass125009a0
private def curve125009a1 : Chart := ⟨125009,43563377,7468540,5749631906565711088231245263931708867499030848061713712931596289199759,2838275722071190094344612124369182363912903040077258138025235143304512,29076325205595611356117607983959728736031599579116979985510838461936713353,-1948297276173336271892519685064643023128296623279049925117014121465086,-961766761455724875391510264201688122286521865588920542093778130657809,154321052372225950171175075847617,-1520477071050889823420173009509344928088036388045380152652183348886450406290536092212616321463966762450139,1621679481434459031351968770843065,-15977900812699247392158058855278580748269630279739368891241634443338652947613705884411510042209144528382402,199398,23,5⟩
private def box125009a1 := curve125009a1.asBox
private theorem pass125009a1 : window curve125009a1 box125009a1 qs29 0 6=true := by decide +kernel
private theorem no125009a1 {u v:ℤ} : ¬ Parameters curve125009a1 u v := by
  apply misses (b:=box125009a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass125009a1
private def shape125009o0 : Shape 125009:=doubleShape curve125009a0 curve125009a1 41 3049 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no125009a0 no125009a1
private def shape125009o1 : Shape 125009:=badShape 125009 41 29706820 32726927 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic125009 : PowerfulEuclid.Cube.Primitive.SquareGoal 125009:=squareGoal (by decide +kernel) (clearNorm 125009 41 (by norm_num) (by decide) (by decide) [shape125009o0,shape125009o1] (by decide +kernel))
private def ws : Array ℕ:=#[3,5,0,3,0,0,3,37,7,3,19,5,3,0,23,3,5,29,3,11,0,3,7,79,3,67,5,3,17,7,3,5]
private def accepted : List ℕ:=[124721,124753,124769,124897,125009]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7793+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7793 {b : ℕ} (lo : 124689≤b) (hi : b<125201) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7793,by omega⟩
  have eq : 16*(7793+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic124721
  · exact viaConic124753
  · exact viaConic124769
  · exact viaConic124897
  · exact viaConic125009
#print axioms conicRange7793
end PrimeQuartic191889.AllSmall

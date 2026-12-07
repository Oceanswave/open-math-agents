import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve119569a0 : Chart := ⟨119569,35255620,21598353,7274455548623,638747910,43190805932965880,3613569994435,317296637,24364,522728134803833027549,10877,233365371952934322798,206164,10,9⟩
private def box119569a0 := curve119569a0.asBox
private theorem pass119569a0 : window curve119569a0 box119569a0 qs29 0 10=true := by decide +kernel
private theorem no119569a0 {u v:ℤ} : ¬ Parameters curve119569a0 u v := by
  apply misses (b:=box119569a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass119569a0
private def shape119569o0 : Shape 119569:=primeShape curve119569a0 (by
  constructor
  · change Nat.Prime 119569;norm_num
  · decide +kernel) no119569a0
theorem viaConic119569 : PowerfulEuclid.Cube.Primitive.SquareGoal 119569:=squareGoal (by decide +kernel) (clearNorm 119569 119569 (by norm_num) (by decide) (by decide) [shape119569o0] (by decide +kernel))
private def curve119617a0 : Chart := ⟨119617,36334727,19781172,2916,121,17159989,-241,-10,0,1,1,-1418231,206102,15,6⟩
private def box119617a0 := curve119617a0.asBox
private theorem pass119617a0 : window curve119617a0 box119617a0 qs29 0 7=true := by decide +kernel
private theorem no119617a0 {u v:ℤ} : ¬ Parameters curve119617a0 u v := by
  apply misses (b:=box119617a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass119617a0
private def shape119617o0 : Shape 119617:=primeShape curve119617a0 (by
  constructor
  · change Nat.Prime 119617;norm_num
  · decide +kernel) no119617a0
theorem viaConic119617 : PowerfulEuclid.Cube.Primitive.SquareGoal 119617:=squareGoal (by decide +kernel) (clearNorm 119617 119617 (by norm_num) (by decide) (by decide) [shape119617o0] (by decide +kernel))
private def curve119633a0 : Chart := ⟨119633,27223004,31162511,1325203984585,39086301236,6673697947075714,-617177564541,-18203377355,184,-571889031107683179,-51347,159591228697207653218,206082,43,2⟩
private def box119633a0 := curve119633a0.asBox
private theorem pass119633a0 : window curve119633a0 box119633a0 qs29 0 3=true := by decide +kernel
private theorem no119633a0 {u v:ℤ} : ¬ Parameters curve119633a0 u v := by
  apply misses (b:=box119633a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass119633a0
private def shape119633o0 : Shape 119633:=primeShape curve119633a0 (by
  constructor
  · change Nat.Prime 119633;norm_num
  · decide +kernel) no119633a0
theorem viaConic119633 : PowerfulEuclid.Cube.Primitive.SquareGoal 119633:=squareGoal (by decide +kernel) (clearNorm 119633 119633 (by norm_num) (by decide) (by decide) [shape119633o0] (by decide +kernel))
private def curve119809a0 : Chart := ⟨119809,40252185,9976148,269928138493133,56543178120192,1581014605277693313,-124943678679025,-26172568439803,-121575,88970552823100736652208,108322,-79271792908936195728073,205854,15,6⟩
private def box119809a0 := curve119809a0.asBox
private theorem pass119809a0 : window curve119809a0 box119809a0 qs29 0 7=true := by decide +kernel
private theorem no119809a0 {u v:ℤ} : ¬ Parameters curve119809a0 u v := by
  apply misses (b:=box119809a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass119809a0
private def shape119809o0 : Shape 119809:=primeShape curve119809a0 (by
  constructor
  · change Nat.Prime 119809;norm_num
  · decide +kernel) no119809a0
theorem viaConic119809 : PowerfulEuclid.Cube.Primitive.SquareGoal 119809:=squareGoal (by decide +kernel) (clearNorm 119809 119809 (by norm_num) (by decide) (by decide) [shape119809o0] (by decide +kernel))
private def curve119921a0 : Chart := ⟨119921,41357356,3762785,24206839717908234049,6017242677686750,155669898434658160456984,8493672631950199867,2111324321838699,-36682697,-2003656751714056946391568894546,45519140,2486314792863169196931466607553,205710,12,5⟩
private def box119921a0 := curve119921a0.asBox
private theorem pass119921a0 : window curve119921a0 box119921a0 qs29 0 6=true := by decide +kernel
private theorem no119921a0 {u v:ℤ} : ¬ Parameters curve119921a0 u v := by
  apply misses (b:=box119921a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass119921a0
private def shape119921o0 : Shape 119921:=primeShape curve119921a0 (by
  constructor
  · change Nat.Prime 119921;norm_num
  · decide +kernel) no119921a0
theorem viaConic119921 : PowerfulEuclid.Cube.Primitive.SquareGoal 119921:=squareGoal (by decide +kernel) (clearNorm 119921 119921 (by norm_num) (by decide) (by decide) [shape119921o0] (by decide +kernel))
private def curve119953a0 : Chart := ⟨119953,37982791,16830864,1006775971826407,48128227798959,6064671311309650732,250378300824413,11969161198924,-197911,-298497739997695303008511,-131258,-197968866594668765668867,205669,18,5⟩
private def box119953a0 := curve119953a0.asBox
private theorem pass119953a0 : window curve119953a0 box119953a0 qs29 0 6=true := by decide +kernel
private theorem no119953a0 {u v:ℤ} : ¬ Parameters curve119953a0 u v := by
  apply misses (b:=box119953a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass119953a0
private def shape119953o0 : Shape 119953:=primeShape curve119953a0 (by
  constructor
  · change Nat.Prime 119953;norm_num
  · decide +kernel) no119953a0
theorem viaConic119953 : PowerfulEuclid.Cube.Primitive.SquareGoal 119953:=squareGoal (by decide +kernel) (clearNorm 119953 119953 (by norm_num) (by decide) (by decide) [shape119953o0] (by decide +kernel))
private def shape119969o0 : Shape 119969:=badShape 119969 17 26744560 31802353 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape119969o1 : Shape 119969:=badShape 119969 17 28945928 29812655 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic119969 : PowerfulEuclid.Cube.Primitive.SquareGoal 119969:=squareGoal (by decide +kernel) (clearNorm 119969 17 (by norm_num) (by decide) (by decide) [shape119969o0,shape119969o1] (by decide +kernel))
private def curve120017a0 : Chart := ⟨120017,38972792,14486407,4606940084549562945748719,15824725206664800200954,28723379676205766867181832574,208697436646148379466312,716870531339575585471,21190276075,27572535500593721300807084484102900653,19855102233,25835223158474596165705425234415269682,205587,10,8⟩
private def box120017a0 := curve120017a0.asBox
private theorem pass120017a0 : window curve120017a0 box120017a0 qs29 0 9=true := by decide +kernel
private theorem no120017a0 {u v:ℤ} : ¬ Parameters curve120017a0 u v := by
  apply misses (b:=box120017a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass120017a0
private def shape120017o0 : Shape 120017:=primeShape curve120017a0 (by
  constructor
  · change Nat.Prime 120017;norm_num
  · decide +kernel) no120017a0
theorem viaConic120017 : PowerfulEuclid.Cube.Primitive.SquareGoal 120017:=squareGoal (by decide +kernel) (clearNorm 120017 120017 (by norm_num) (by decide) (by decide) [shape120017o0] (by decide +kernel))
private def curve120049a0 : Chart := ⟨120049,40003785,11393632,151907807255210858137,4413229179435619353,952402650777995883211464,-64256470954787084189,-1866780501339217268,-56145289,22618858938787423272059926231720,150262052,-60535019385878316748040584180569,205546,11,7⟩
private def box120049a0 := curve120049a0.asBox
private theorem pass120049a0 : window curve120049a0 box120049a0 qs29 0 8=true := by decide +kernel
private theorem no120049a0 {u v:ℤ} : ¬ Parameters curve120049a0 u v := by
  apply misses (b:=box120049a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass120049a0
private def shape120049o0 : Shape 120049:=primeShape curve120049a0 (by
  constructor
  · change Nat.Prime 120049;norm_num
  · decide +kernel) no120049a0
theorem viaConic120049 : PowerfulEuclid.Cube.Primitive.SquareGoal 120049:=squareGoal (by decide +kernel) (clearNorm 120049 120049 (by norm_num) (by decide) (by decide) [shape120049o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,5,3,0,0,3,5,19,3,11,67,3,23,7,3,0,5,3,29,13,3,5,0,3,0,0,3,7,0,3,0,5]
private def accepted : List ℕ:=[119569,119617,119633,119809,119921,119953,119969,120017,120049]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7473+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7473 {b : ℕ} (lo : 119569≤b) (hi : b<120081) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7473,by omega⟩
  have eq : 16*(7473+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic119569
  · exact viaConic119617
  · exact viaConic119633
  · exact viaConic119809
  · exact viaConic119921
  · exact viaConic119953
  · exact viaConic119969
  · exact viaConic120017
  · exact viaConic120049
#print axioms conicRange7473
end PrimeQuartic191889.AllSmall

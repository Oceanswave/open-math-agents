import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve89393a0 : Chart := ⟨89393,26156041,5496424,469367825391040212989731819579,300597803210466416194271879728,1359378855464297514578165174478769,3276294386021567317872241537,2098241170000032086076060803,-486513502754,-4616416773664803004981432614426880413292917,-8086817973453,-76733989759579191571821377968126659734320600,256419,20,14⟩
private def box89393a0 := curve89393a0.asBox
private theorem pass89393a0 : window curve89393a0 box89393a0 qs29 0 15=true := by decide +kernel
private theorem no89393a0 {u v:ℤ} : ¬ Parameters curve89393a0 u v := by
  apply misses (b:=box89393a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass89393a0
private def shape89393o0 : Shape 89393:=primeShape curve89393a0 (by
  constructor
  · change Nat.Prime 89393;norm_num
  · decide +kernel) no89393a0
theorem viaConic89393 : PowerfulEuclid.Cube.Primitive.SquareGoal 89393:=squareGoal (by decide +kernel) (clearNorm 89393 89393 (by norm_num) (by decide) (by decide) [shape89393o0] (by decide +kernel))
private def curve89521a0 : Chart := ⟨89521,25013340,9578881,1406045098995939,154611061898788,6684893529726655386,-108125739595837,-11889686489745,-94661,48662612739475050098828,1108928,-570069340276994626678285,256144,56,2⟩
private def box89521a0 := curve89521a0.asBox
private theorem pass89521a0 : window curve89521a0 box89521a0 qs29 0 3=true := by decide +kernel
private theorem no89521a0 {u v:ℤ} : ¬ Parameters curve89521a0 u v := by
  apply misses (b:=box89521a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass89521a0
private def shape89521o0 : Shape 89521:=primeShape curve89521a0 (by
  constructor
  · change Nat.Prime 89521;norm_num
  · decide +kernel) no89521a0
theorem viaConic89521 : PowerfulEuclid.Cube.Primitive.SquareGoal 89521:=squareGoal (by decide +kernel) (clearNorm 89521 89521 (by norm_num) (by decide) (by decide) [shape89521o0] (by decide +kernel))
private def curve89633a0 : Chart := ⟨89633,23974324,12056119,807482032455956503348,30174689877431562639,3875896800988039906981034,15997028819460491041,597790866156373900,-199550361,-15322554776793243011503778580668,-400547765,-30756221332692088466628771468579,255904,20,7⟩
private def box89633a0 := curve89633a0.asBox
private theorem pass89633a0 : window curve89633a0 box89633a0 qs29 0 8=true := by decide +kernel
private theorem no89633a0 {u v:ℤ} : ¬ Parameters curve89633a0 u v := by
  apply misses (b:=box89633a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass89633a0
private def shape89633o0 : Shape 89633:=primeShape curve89633a0 (by
  constructor
  · change Nat.Prime 89633;norm_num
  · decide +kernel) no89633a0
theorem viaConic89633 : PowerfulEuclid.Cube.Primitive.SquareGoal 89633:=squareGoal (by decide +kernel) (clearNorm 89633 89633 (by norm_num) (by decide) (by decide) [shape89633o0] (by decide +kernel))
private def curve89681a0 : Chart := ⟨89681,22129585,15217004,359715714517,23124766049,1611977672675896,-138632733984,-8912175395,-2169,1347488140093408523,-10255,6370904046407517014,255801,17,9⟩
private def box89681a0 := curve89681a0.asBox
private theorem pass89681a0 : window curve89681a0 box89681a0 qs29 0 10=true := by decide +kernel
private theorem no89681a0 {u v:ℤ} : ¬ Parameters curve89681a0 u v := by
  apply misses (b:=box89681a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass89681a0
private def shape89681o0 : Shape 89681:=primeShape curve89681a0 (by
  constructor
  · change Nat.Prime 89681;norm_num
  · decide +kernel) no89681a0
theorem viaConic89681 : PowerfulEuclid.Cube.Primitive.SquareGoal 89681:=squareGoal (by decide +kernel) (clearNorm 89681 89681 (by norm_num) (by decide) (by decide) [shape89681o0] (by decide +kernel))
private def curve89777a0 : Chart := ⟨89777,23510968,13070153,38019429420692115632092576096469559400390243,21675283533715392321570866002646875408437276,37375613064951209737914808794017760300603967516,5987938506266013367081186527629339121328364,3413787815424961897567877058351913103741755,12236020313717503229,72027816775450142952699084264970916293282417716515924723460714120,50473403895927313473,297113685221124225677596983797074019471488293827657211560248829309,255596,46,17⟩
private def box89777a0 := curve89777a0.asBox
private theorem pass89777a0 : window curve89777a0 box89777a0 qs29 0 18=true := by decide +kernel
private theorem no89777a0 {u v:ℤ} : ¬ Parameters curve89777a0 u v := by
  apply misses (b:=box89777a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass89777a0
private def curve89777a1 : Chart := ⟨89777,23510968,13070153,98735992189009221950424389412900088304072596834000906928268203,56290445652659284207038731021759942457329533109928687932851836,97064009095918392649397646371019052048151889066832445672309461844,42165682997563472402307042307556409999856514447432754455330034,24039107062782063690030804351972347304009598425881658987682475,15929766456719301817781634633,660315175926148935795131669494703621089552469044859630580038641304172806306202843312121763309,-115446491532289328339318228866,-4785448083832102965849077281289058906290650494335425706164119639447838674698406247168260355715,255596,85,9⟩
private def box89777a1 := curve89777a1.asBox
private theorem pass89777a1 : window curve89777a1 box89777a1 qs29 0 10=true := by decide +kernel
private theorem no89777a1 {u v:ℤ} : ¬ Parameters curve89777a1 u v := by
  apply misses (b:=box89777a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass89777a1
private def shape89777o0 : Shape 89777:=doubleShape curve89777a0 curve89777a1 17 5281 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no89777a0 no89777a1
private def shape89777o1 : Shape 89777:=badShape 89777 17 15372448 22074473 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic89777 : PowerfulEuclid.Cube.Primitive.SquareGoal 89777:=squareGoal (by decide +kernel) (clearNorm 89777 17 (by norm_num) (by decide) (by decide) [shape89777o0,shape89777o1] (by decide +kernel))
private def curve89809a0 : Chart := ⟨89809,24772473,10521080,261069605543483,31523019185403,1220917156804301220,121189157253456,14633063551043,-64446,-36524948819127489106259,313399,177619750410665300537077,255527,19,7⟩
private def box89809a0 := curve89809a0.asBox
private theorem pass89809a0 : window curve89809a0 box89809a0 qs29 0 8=true := by decide +kernel
private theorem no89809a0 {u v:ℤ} : ¬ Parameters curve89809a0 u v := by
  apply misses (b:=box89809a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass89809a0
private def shape89809o0 : Shape 89809:=primeShape curve89809a0 (by
  constructor
  · change Nat.Prime 89809;norm_num
  · decide +kernel) no89809a0
theorem viaConic89809 : PowerfulEuclid.Cube.Primitive.SquareGoal 89809:=squareGoal (by decide +kernel) (clearNorm 89809 89809 (by norm_num) (by decide) (by decide) [shape89809o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,139,0,3,5,11,3,131,109,3,0,7,3,43,5,3,11,0,3,5,0,3,13,53,3,7,0,3,0,5,3,59]
private def accepted : List ℕ:=[89393,89521,89633,89681,89777,89809]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5585+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5585 {b : ℕ} (lo : 89361≤b) (hi : b<89873) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5585,by omega⟩
  have eq : 16*(5585+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic89393
  · exact viaConic89521
  · exact viaConic89633
  · exact viaConic89681
  · exact viaConic89777
  · exact viaConic89809
#print axioms conicRange5585
end PrimeQuartic191889.AllSmall

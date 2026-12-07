import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve115057a0 : Chart := ⟨115057,36456228,13931297,4880620978407929,208601529998706,28956013843765721028,-2195696387005700,-93845768349631,-347981,4533060468500028480458239,-713535,9295039963076052490807744,212199,21,4⟩
private def box115057a0 := curve115057a0.asBox
private theorem pass115057a0 : window curve115057a0 box115057a0 qs29 0 5=true := by decide +kernel
private theorem no115057a0 {u v:ℤ} : ¬ Parameters curve115057a0 u v := by
  apply misses (b:=box115057a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass115057a0
private def shape115057o0 : Shape 115057:=primeShape curve115057a0 (by
  constructor
  · change Nat.Prime 115057;norm_num
  · decide +kernel) no115057a0
theorem viaConic115057 : PowerfulEuclid.Cube.Primitive.SquareGoal 115057:=squareGoal (by decide +kernel) (clearNorm 115057 115057 (by norm_num) (by decide) (by decide) [shape115057o0] (by decide +kernel))
private def curve115153a0 : Chart := ⟨115153,27839656,27420921,348126643635350046155,27984373095805092,1836685533157209183116564,-20779729768262940418,-1670391282300661,64494952,-7070712217843531356710347588707,218922837,-24000954033439204772328356510380,212066,11,9⟩
private def box115153a0 := curve115153a0.asBox
private theorem pass115153a0 : window curve115153a0 box115153a0 qs29 0 10=true := by decide +kernel
private theorem no115153a0 {u v:ℤ} : ¬ Parameters curve115153a0 u v := by
  apply misses (b:=box115153a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass115153a0
private def shape115153o0 : Shape 115153:=primeShape curve115153a0 (by
  constructor
  · change Nat.Prime 115153;norm_num
  · decide +kernel) no115153a0
theorem viaConic115153 : PowerfulEuclid.Cube.Primitive.SquareGoal 115153:=squareGoal (by decide +kernel) (clearNorm 115153 115153 (by norm_num) (by decide) (by decide) [shape115153o0] (by decide +kernel))
private def curve115201a0 : Chart := ⟨115201,32457376,21803265,78941522440,912266901,446205488186332,-10091053541,-116614601,-289,16484043923457378,7959,-453967147359160109,212000,24,4⟩
private def box115201a0 := curve115201a0.asBox
private theorem pass115201a0 : window curve115201a0 box115201a0 qs29 0 5=true := by decide +kernel
private theorem no115201a0 {u v:ℤ} : ¬ Parameters curve115201a0 u v := by
  apply misses (b:=box115201a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass115201a0
private def shape115201o0 : Shape 115201:=primeShape curve115201a0 (by
  constructor
  · change Nat.Prime 115201;norm_num
  · decide +kernel) no115201a0
theorem viaConic115201 : PowerfulEuclid.Cube.Primitive.SquareGoal 115201:=squareGoal (by decide +kernel) (clearNorm 115201 115201 (by norm_num) (by decide) (by decide) [shape115201o0] (by decide +kernel))
private def curve115249a0 : Chart := ⟨115249,39118968,694135,242416423919041953540079,52584894038368553761116,1474105454517034947988393440,-415944789947005265129,-90226612337451639797,674968587,-1707205349353420338428472064419883,-7523494526,19029256098726229396426232528073057,211933,11,7⟩
private def box115249a0 := curve115249a0.asBox
private theorem pass115249a0 : window curve115249a0 box115249a0 qs29 0 8=true := by decide +kernel
private theorem no115249a0 {u v:ℤ} : ¬ Parameters curve115249a0 u v := by
  apply misses (b:=box115249a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass115249a0
private def shape115249o0 : Shape 115249:=primeShape curve115249a0 (by
  constructor
  · change Nat.Prime 115249;norm_num
  · decide +kernel) no115249a0
theorem viaConic115249 : PowerfulEuclid.Cube.Primitive.SquareGoal 115249:=squareGoal (by decide +kernel) (clearNorm 115249 115249 (by norm_num) (by decide) (by decide) [shape115249o0] (by decide +kernel))
private def curve115361a0 : Chart := ⟨115361,34443695,18678184,436468255272,1930960061,2555399718399173,127810591723,565441232,-2059,-1540740051373120401,16311,12205444865442917368,211779,29,3⟩
private def box115361a0 := curve115361a0.asBox
private theorem pass115361a0 : window curve115361a0 box115361a0 qs29 0 4=true := by decide +kernel
private theorem no115361a0 {u v:ℤ} : ¬ Parameters curve115361a0 u v := by
  apply misses (b:=box115361a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass115361a0
private def shape115361o0 : Shape 115361:=primeShape curve115361a0 (by
  constructor
  · change Nat.Prime 115361;norm_num
  · decide +kernel) no115361a0
theorem viaConic115361 : PowerfulEuclid.Cube.Primitive.SquareGoal 115361:=squareGoal (by decide +kernel) (clearNorm 115361 115361 (by norm_num) (by decide) (by decide) [shape115361o0] (by decide +kernel))
private def shape115393o0 : Shape 115393:=badShape 115393 257 14303161 36495756 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve115393a0 : Chart := ⟨115393,26662599,28733716,125220178439351304857487052539245418557252991150817,28653258026793306069485660666392250695244810885925,435879109902946734031276110630085400791113815873676156,8668866813822794135507424579922482620632355131583,1983636189567283159548159138155855037794453299228,-20090102624346033404479,-606228323176718783673711152553652075394922034399461996684424453339583897748,195751349782623754503343,5906889315462730841294062776024954779680019495042386394412941331800935161235,211735,26,6⟩
private def box115393a0 := curve115393a0.asBox
private theorem pass115393a0 : window curve115393a0 box115393a0 qs29 0 7=true := by decide +kernel
private theorem no115393a0 {u v:ℤ} : ¬ Parameters curve115393a0 u v := by
  apply misses (b:=box115393a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass115393a0
private def curve115393a1 : Chart := ⟨115393,26662599,28733716,258375747977219644050954170888503232547762595876853300245085710058359666972,59122316122897750968852336780659667016199073143302198069679831580523052625,899380534770319348638984622767167867355333985915637493255462743659822193529171,-86901582939855020034945446472441074868527715701281975051910314668715545921,-19885081701256713253382552154181271369248166199505241753841098965710909692,79690085048427265044836509131045449,-24105920208555094062270998054942763454550204961668056980255537197558377882509954489557673240963889040280829391596,35132464362717997425736531857032919,-10627424756077601409314840804936406850635415565187372888561132113607947954032597112749880168818161956505215312525,211735,24,6⟩
private def box115393a1 := curve115393a1.asBox
private theorem pass115393a1 : window curve115393a1 box115393a1 qs29 0 7=true := by decide +kernel
private theorem no115393a1 {u v:ℤ} : ¬ Parameters curve115393a1 u v := by
  apply misses (b:=box115393a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass115393a1
private def shape115393o1 : Shape 115393:=doubleShape curve115393a0 curve115393a1 257 449 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no115393a0 no115393a1
theorem viaConic115393 : PowerfulEuclid.Cube.Primitive.SquareGoal 115393:=squareGoal (by decide +kernel) (clearNorm 115393 257 (by norm_num) (by decide) (by decide) [shape115393o0,shape115393o1] (by decide +kernel))
private def ws : Array ℕ:=#[7,23,3,47,5,3,0,7,3,5,19,3,0,53,3,0,29,3,0,5,3,7,11,3,5,0,3,0,7,3,67,263]
private def accepted : List ℕ:=[115057,115153,115201,115249,115361,115393]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7185+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7185 {b : ℕ} (lo : 114961≤b) (hi : b<115473) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7185,by omega⟩
  have eq : 16*(7185+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic115057
  · exact viaConic115153
  · exact viaConic115201
  · exact viaConic115249
  · exact viaConic115361
  · exact viaConic115393
#print axioms conicRange7185
end PrimeQuartic191889.AllSmall

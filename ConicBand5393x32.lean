import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve86353a0 : Chart := ⟨86353,23943124,8405199,28611070204241359042,75398015912625,139998734062259821684144,-9292597910962579651,-24488543775497,41807345,-1900989594229505163280183803374,-75242299,3421284643760686121483471636585,263160,14,9⟩
private def box86353a0 := curve86353a0.asBox
private theorem pass86353a0 : window curve86353a0 box86353a0 qs29 0 10=true := by decide +kernel
private theorem no86353a0 {u v:ℤ} : ¬ Parameters curve86353a0 u v := by
  apply misses (b:=box86353a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass86353a0
private def shape86353o0 : Shape 86353:=primeShape curve86353a0 (by
  constructor
  · change Nat.Prime 86353;norm_num
  · decide +kernel) no86353a0
theorem viaConic86353 : PowerfulEuclid.Cube.Primitive.SquareGoal 86353:=squareGoal (by decide +kernel) (clearNorm 86353 86353 (by norm_num) (by decide) (by decide) [shape86353o0] (by decide +kernel))
private def curve86369a0 : Chart := ⟨86369,2936180,25212247,981342,6383,1584822304,-354839,-2308,-4,2292194817,-7,4011340930,263123,24,14⟩
private def box86369a0 := curve86369a0.asBox
private theorem pass86369a0 : window curve86369a0 box86369a0 qs29 0 15=true := by decide +kernel
private theorem no86369a0 {u v:ℤ} : ¬ Parameters curve86369a0 u v := by
  apply misses (b:=box86369a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass86369a0
private def shape86369o0 : Shape 86369:=primeShape curve86369a0 (by
  constructor
  · change Nat.Prime 86369;norm_num
  · decide +kernel) no86369a0
theorem viaConic86369 : PowerfulEuclid.Cube.Primitive.SquareGoal 86369:=squareGoal (by decide +kernel) (clearNorm 86369 86369 (by norm_num) (by decide) (by decide) [shape86369o0] (by decide +kernel))
private def curve86561a0 : Chart := ⟨86561,630016,25459535,702901615,93312,554916831136,-151266368,-20081,-12,1433035607773,205,-24481024966122,262685,36,19⟩
private def box86561a0 := curve86561a0.asBox
private theorem pass86561a0 : window curve86561a0 box86561a0 qs29 0 20=true := by decide +kernel
private theorem no86561a0 {u v:ℤ} : ¬ Parameters curve86561a0 u v := by
  apply misses (b:=box86561a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤19 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass86561a0
private def shape86561o0 : Shape 86561:=primeShape curve86561a0 (by
  constructor
  · change Nat.Prime 86561;norm_num
  · decide +kernel) no86561a0
theorem viaConic86561 : PowerfulEuclid.Cube.Primitive.SquareGoal 86561:=squareGoal (by decide +kernel) (clearNorm 86561 86561 (by norm_num) (by decide) (by decide) [shape86561o0] (by decide +kernel))
private def shape86609o0 : Shape 86609:=badShape 86609 257 3900377 25188320 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve86609a0 : Chart := ⟨86609,24869248,5584345,1207364233795494069081421475772037261465427369,399697301971912812640852228018196309554145184,5185533753617714284245628474197926285527089023720,-415185321342630148280587315191925596872242133,-137446884804026423621058092235568662359348359,107148970928552868886,-191066766670798259379060176281013179025783145523829748243307240891745,-593281896478198678709,1057933199937076078601286629519535621873238386540712439911357964077121,262576,18,9⟩
private def box86609a0 := curve86609a0.asBox
private theorem pass86609a0 : window curve86609a0 box86609a0 qs29 0 10=true := by decide +kernel
private theorem no86609a0 {u v:ℤ} : ¬ Parameters curve86609a0 u v := by
  apply misses (b:=box86609a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass86609a0
private def curve86609a1 : Chart := ⟨86609,24869248,5584345,72491620290386226611632576203477843400847011815257529710534608477145353,23998313213697154224953429355010235855203944982711970260895771579703456,311345767373384529979815845850348050297451873373130338216201885155800987272,-29807308252818581291767664683856242203479349268375439947708579941749013,-9867693902314750272338902257488160191821729261119967029782856683222759,2422976054646706191034252963687117,-310189462424986613006372390536184951894786150801114037415260325019891608377281118374487179663480328377400181,808157056401747439618526529583391,-103460289010891403098856285738517119419646302114994463068454169684730023899803114298369292878437272269337810,262576,18,9⟩
private def box86609a1 := curve86609a1.asBox
private theorem pass86609a1 : window curve86609a1 box86609a1 qs29 0 10=true := by decide +kernel
private theorem no86609a1 {u v:ℤ} : ¬ Parameters curve86609a1 u v := by
  apply misses (b:=box86609a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass86609a1
private def shape86609o1 : Shape 86609:=doubleShape curve86609a0 curve86609a1 257 337 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no86609a0 no86609a1
theorem viaConic86609 : PowerfulEuclid.Cube.Primitive.SquareGoal 86609:=squareGoal (by decide +kernel) (clearNorm 86609 257 (by norm_num) (by decide) (by decide) [shape86609o0,shape86609o1] (by decide +kernel))
private def curve86657a0 : Chart := ⟨86657,13275808,21782977,946864277525728158788259214320340097503381,110318947886457919380127747293817700025744,2681437966299182998825207340753561994350910688,-51170916053792269431200869660946281854079,-5961912129784865895158334816584117580275,2092038032038766045,-303160621872202517139862275483972351230358754059653213073102918,-21540520112092559658,3121471681023272499481506853840806840719790418841156297713184801,262467,36,6⟩
private def box86657a0 := curve86657a0.asBox
private theorem pass86657a0 : window curve86657a0 box86657a0 qs29 0 7=true := by decide +kernel
private theorem no86657a0 {u v:ℤ} : ¬ Parameters curve86657a0 u v := by
  apply misses (b:=box86657a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass86657a0
private def curve86657a1 : Chart := ⟨86657,13275808,21782977,3151846411704737401296628808638994248349321016188484256469611647901,367220929432018189277922542876120576434128264080968316528427061776,8925757189165144422670431756531516803189826433138040571435272445103936,994985214656721045875426832201452244572515404332941723887407987869,115925507645448586660995662274051536485725530716520672179669019845,-17533323220913343881543665598986,-49403860671135397840381628067349005105361241613399208312172697242124706027024624146320951273458270663,-10538631211632018128531867399683,-29694830893377294047353332794015831475291697487001201976643806097186946313132294722274620207230507298,262467,17,15⟩
private def box86657a1 := curve86657a1.asBox
private theorem pass86657a1 : window curve86657a1 box86657a1 qs29 0 16=true := by decide +kernel
private theorem no86657a1 {u v:ℤ} : ¬ Parameters curve86657a1 u v := by
  apply misses (b:=box86657a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass86657a1
private def shape86657o0 : Shape 86657:=doubleShape curve86657a0 curve86657a1 193 449 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no86657a0 no86657a1
private def curve86657a2 : Chart := ⟨86657,21418657,13855912,13940029439184742716850310687318886332237,1721876898827723937036766368721417316124,58596053423379241745831601159084264093073483,-3388200410249600377848826646933979172874,-418511599308975241074571094232910949875,-257743717370183225,3670809559419973129740893398394411589852927210532072862603707,-3327317972009672582,47387966401294486135586377137410277600051687966940441486078971,262467,32,5⟩
private def box86657a2 := curve86657a2.asBox
private theorem pass86657a2 : window curve86657a2 box86657a2 qs29 0 6=true := by decide +kernel
private theorem no86657a2 {u v:ℤ} : ¬ Parameters curve86657a2 u v := by
  apply misses (b:=box86657a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass86657a2
private def curve86657a3 : Chart := ⟨86657,21418657,13855912,63765739797791642383291417272867960595446426384831598048882840337,7876364592591442265201781432812262804737930711061387874869555912,268035351867321214655405068380536088136913802346516011494639421289087,18932970603756374666671628245460516875621237330906166926438102621,2338606589822169840407956781334342317394855111050575369512953369,902352160472117820920999848544,71812409453156845530753461588971665532717176361769596037620040246909723453658033711995098029650057,5403994815837467527098596812473,430069218424227850623232083642683989556128865689274660237257661572473361676444359018601834078386840,262467,36,4⟩
private def box86657a3 := curve86657a3.asBox
private theorem pass86657a3 : window curve86657a3 box86657a3 qs29 0 5=true := by decide +kernel
private theorem no86657a3 {u v:ℤ} : ¬ Parameters curve86657a3 u v := by
  apply misses (b:=box86657a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass86657a3
private def shape86657o1 : Shape 86657:=doubleShape curve86657a2 curve86657a3 193 449 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no86657a2 no86657a3
theorem viaConic86657 : PowerfulEuclid.Cube.Primitive.SquareGoal 86657:=squareGoal (by decide +kernel) (clearNorm 86657 193 (by norm_num) (by decide) (by decide) [shape86657o0,shape86657o1] (by decide +kernel))
private def curve86689a0 : Chart := ⟨86689,23484060,9998263,31100061329713431,858357682466510,148872421649720140260,10446799327820689,288330314373161,1330661,66543200995265583034602437,104108,5206194191619886145732377,262394,21,6⟩
private def box86689a0 := curve86689a0.asBox
private theorem pass86689a0 : window curve86689a0 box86689a0 qs29 0 7=true := by decide +kernel
private theorem no86689a0 {u v:ℤ} : ¬ Parameters curve86689a0 u v := by
  apply misses (b:=box86689a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass86689a0
private def shape86689o0 : Shape 86689:=primeShape curve86689a0 (by
  constructor
  · change Nat.Prime 86689;norm_num
  · decide +kernel) no86689a0
theorem viaConic86689 : PowerfulEuclid.Cube.Primitive.SquareGoal 86689:=squareGoal (by decide +kernel) (clearNorm 86689 86689 (by norm_num) (by decide) (by decide) [shape86689o0] (by decide +kernel))
private def curve86753a0 : Chart := ⟨86753,23637679,9704144,160876153200961,5232685810023,771222796475795852,-15730520269036,-511653645107,45397,-3423406145676706819734,-211521,15950884228906815499195,262249,14,9⟩
private def box86753a0 := curve86753a0.asBox
private theorem pass86753a0 : window curve86753a0 box86753a0 qs29 0 10=true := by decide +kernel
private theorem no86753a0 {u v:ℤ} : ¬ Parameters curve86753a0 u v := by
  apply misses (b:=box86753a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass86753a0
private def shape86753o0 : Shape 86753:=primeShape curve86753a0 (by
  constructor
  · change Nat.Prime 86753;norm_num
  · decide +kernel) no86753a0
theorem viaConic86753 : PowerfulEuclid.Cube.Primitive.SquareGoal 86753:=squareGoal (by decide +kernel) (clearNorm 86753 86753 (by norm_num) (by decide) (by decide) [shape86753o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,5,37,3,0,0,3,7,103,3,11,5,3,67,7,3,5,0,3,13,0,3,23,0,3,0,5,3,7,0,3,5]
private def accepted : List ℕ:=[86353,86369,86561,86609,86657,86689,86753]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5393+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5393 {b : ℕ} (lo : 86289≤b) (hi : b<86801) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5393,by omega⟩
  have eq : 16*(5393+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic86353
  · exact viaConic86369
  · exact viaConic86561
  · exact viaConic86609
  · exact viaConic86657
  · exact viaConic86689
  · exact viaConic86753
#print axioms conicRange5393
end PrimeQuartic191889.AllSmall

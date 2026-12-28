import DeepFloorChunks
import DeepFloorHarbor

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Chart
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

def xInlet (i : ℕ) : ℕ :=
    if i=12 then 44848218 else
    if i=13 then 46407094 else
    if i=14 then 10076932 else
    if i=15 then 28689000 else
    if i=16 then 5993213 else
    if i=17 then 5342663 else
    if i=18 then 2944388 else
    if i=19 then 2977683 else
    if i=20 then 31645166 else
    0

def yInlet (i : ℕ) : ℕ :=
    if i=24 then 1528543 else
    if i=25 then 13242822 else
    if i=26 then 10413241 else
    if i=27 then 32914868 else
    0

def limitInlet (i : ℕ) : ℕ :=
    if i=0 then 6269412547223 else
    if i=1 then 7599230414305 else
    if i=2 then 8871482928673 else
    if i=3 then 10093020763504 else
    if i=4 then 11268217582995 else
    if i=5 then 12400089852412 else
    if i=6 then 13490809200878 else
    if i=7 then 15554773888046 else
    if i=8 then 17468591468473 else
    if i=9 then 19236959835287 else
    if i=10 then 20862433784897 else
    if i=11 then 22346327512073 else
    if i=12 then 23035386435207 else
    if i=13 then 23689236334838 else
    if i=14 then 24307889985483 else
    if i=15 then 24891346837146 else
    if i=16 then 25439596831667 else
    if i=17 then 25952623385021 else
    if i=18 then 26430405665851 else
    if i=19 then 27280143060368 else
    if i=20 then 28289817574166 else
    if i=21 then 28981048111427 else
    if i=22 then 29264726473435 else
    if i=23 then 29353387606229 else
    if i=24 then 29406586955216 else
    if i=25 then 29424320519284 else
    0

def xOcean (i : ℕ) : ℕ :=
    if i=0 then 391566995 else
    0

def yOcean (i : ℕ) : ℕ :=
    if i=2 then 45885668 else
    if i=5 then 14277940 else
    if i=6 then 19056535 else
    if i=7 then 1677575 else
    if i=8 then 8484111 else
    if i=9 then 33833448 else
    if i=10 then 18666725 else
    if i=11 then 30962817 else
    if i=12 then 26456794 else
    if i=13 then 25125037 else
    if i=14 then 21583440 else
    if i=15 then 6593637 else
    if i=16 then 25035088 else
    if i=17 then 20811994 else
    if i=18 then 19080905 else
    if i=19 then 17487061 else
    if i=20 then 12994975 else
    if i=21 then 10174754 else
    if i=22 then 11179422 else
    if i=23 then 14492298 else
    if i=24 then 7706771 else
    0

def limitOcean (i : ℕ) : ℕ :=
    if i=0 then 12206495149243 else
    if i=1 then 14605423996588 else
    if i=2 then 16803184744645 else
    if i=3 then 18832927009272 else
    if i=4 then 20725303572017 else
    if i=5 then 22505927032326 else
    if i=6 then 24191020130469 else
    if i=7 then 27306989549587 else
    if i=8 then 30120712156346 else
    if i=9 then 32665549560740 else
    if i=10 then 34962513153236 else
    if i=11 then 37026681077486 else
    if i=12 then 37975133744304 else
    if i=13 then 38869424036162 else
    if i=14 then 39710589986221 else
    if i=15 then 40499558685418 else
    if i=16 then 41237158966122 else
    if i=17 then 41924132295172 else
    if i=18 then 42561145017915 else
    if i=19 then 43687622869418 else
    if i=20 then 45015673825915 else
    if i=21 then 45918509874877 else
    if i=22 then 46287568636151 else
    if i=23 then 46402742274551 else
    if i=24 then 46471810714488 else
    if i=25 then 46494827585587 else
    0

def lengths (i : ℕ) : ℕ :=
    if i=0 then 4 else
    if i=1 then 5 else
    if i=2 then 6 else
    if i=3 then 7 else
    if i=4 then 8 else
    if i=5 then 9 else
    if i=6 then 10 else
    if i=7 then 12 else
    if i=8 then 14 else
    if i=9 then 16 else
    if i=10 then 18 else
    if i=11 then 20 else
    if i=12 then 21 else
    if i=13 then 22 else
    if i=14 then 23 else
    if i=15 then 24 else
    if i=16 then 25 else
    if i=17 then 26 else
    if i=18 then 27 else
    if i=19 then 29 else
    if i=20 then 32 else
    if i=21 then 35 else
    if i=22 then 37 else
    if i=23 then 38 else
    if i=24 then 39 else
    if i=25 then 40 else
    0

private def driftTable (i : ℕ) : ℕ :=
  (if i<257 then
    (if i<128 then
     (if i<64 then
      (if i<32 then
       (if i<16 then
        0 else
        (if i<24 then
         0 else
         (if i<28 then
          (if i<26 then
           (if i<25 then
            604633516 else
            0) else
           (if i<27 then
            0 else
            381666988)) else
          (if i<30 then
           0 else
           (if i<31 then
            0 else
            84378285))))) else
       (if i<48 then
        (if i<40 then
         (if i<36 then
          (if i<34 then
           0 else
           (if i<35 then
            39143567 else
            143899887)) else
          (if i<38 then
           (if i<37 then
            314268960 else
            550250785) else
           (if i<39 then
            851845363 else
            1219052693))) else
         (if i<44 then
          (if i<42 then
           (if i<41 then
            1651872776 else
            2150305611) else
           (if i<43 then
            2714351199 else
            3344009539)) else
          (if i<46 then
           (if i<45 then
            4039280632 else
            4800164478) else
           (if i<47 then
            5626661076 else
            6518770427)))) else
        (if i<56 then
         (if i<52 then
          (if i<50 then
           (if i<49 then
            7476492530 else
            8499827386) else
           (if i<51 then
            9588774994 else
            10743335355)) else
          (if i<54 then
           (if i<53 then
            11963508469 else
            13249294335) else
           (if i<55 then
            14600692953 else
            16017704324))) else
         (if i<60 then
          (if i<58 then
           (if i<57 then
            17500328448 else
            19048565324) else
           (if i<59 then
            20662414953 else
            22341877335)) else
          (if i<62 then
           (if i<61 then
            24086952469 else
            25897640355) else
           (if i<63 then
            27773940994 else
            29715854386)))))) else
      (if i<96 then
       (if i<80 then
        (if i<72 then
         (if i<68 then
          (if i<66 then
           (if i<65 then
            31723380530 else
            33796519427) else
           (if i<67 then
            35935271077 else
            38139635479)) else
          (if i<70 then
           (if i<69 then
            40409612633 else
            42745202540) else
           (if i<71 then
            45146405200 else
            47613220612))) else
         (if i<76 then
          (if i<74 then
           (if i<73 then
            50145648777 else
            52743689694) else
           (if i<75 then
            55407343364 else
            58136609786)) else
          (if i<78 then
           (if i<77 then
            60931488961 else
            63791980889) else
           (if i<79 then
            66718085569 else
            69709803002)))) else
        (if i<88 then
         (if i<84 then
          (if i<82 then
           (if i<81 then
            72767133187 else
            75765108899) else
           (if i<83 then
            78751665135 else
            81726801893)) else
          (if i<86 then
           (if i<85 then
            84690519175 else
            87642816979) else
           (if i<87 then
            90583695307 else
            93513154157))) else
         (if i<92 then
          (if i<90 then
           (if i<89 then
            96431193531 else
            99337813427) else
           (if i<91 then
            102233013847 else
            105116794790)) else
          (if i<94 then
           (if i<93 then
            107989156255 else
            110850098244) else
           (if i<95 then
            113699620756 else
            116537723790))))) else
       (if i<112 then
        (if i<104 then
         (if i<100 then
          (if i<98 then
           (if i<97 then
            119364407348 else
            122179253727) else
           (if i<99 then
            124979063565 else
            127763836861)) else
          (if i<102 then
           (if i<101 then
            130533573616 else
            133288273829) else
           (if i<103 then
            136027937500 else
            138752564630))) else
         (if i<108 then
          (if i<106 then
           (if i<105 then
            141462155218 else
            144156709265) else
           (if i<107 then
            146836226769 else
            149500707733)) else
          (if i<110 then
           (if i<109 then
            152150152154 else
            154784560034) else
           (if i<111 then
            157403931373 else
            160008266170)))) else
        (if i<120 then
         (if i<116 then
          (if i<114 then
           (if i<113 then
            162597564425 else
            165172795138) else
           (if i<115 then
            167741380318 else
            170303319963)) else
          (if i<118 then
           (if i<117 then
            172858614075 else
            175407262653) else
           (if i<119 then
            177949265696 else
            180484623206))) else
         (if i<124 then
          (if i<122 then
           (if i<121 then
            183013335182 else
            185535401624) else
           (if i<123 then
            188050822533 else
            190559597907)) else
          (if i<126 then
           (if i<125 then
            193061727747 else
            195557212053) else
           (if i<127 then
            198046050826 else
            200528244065))))))) else
     (if i<192 then
      (if i<160 then
       (if i<144 then
        (if i<136 then
         (if i<132 then
          (if i<130 then
           (if i<129 then
            203003791769 else
            205472507976) else
           (if i<131 then
            207932968305 else
            210385172756)) else
          (if i<134 then
           (if i<133 then
            212829121329 else
            215264814024) else
           (if i<135 then
            217692250841 else
            220111431780))) else
         (if i<140 then
          (if i<138 then
           (if i<137 then
            222522356841 else
            224925026025) else
           (if i<139 then
            227319439330 else
            229705596757)) else
          (if i<142 then
           (if i<141 then
            232083498306 else
            234453143977) else
           (if i<143 then
            236814533770 else
            239167667685)))) else
        (if i<152 then
         (if i<148 then
          (if i<146 then
           (if i<145 then
            241512545722 else
            243848426284) else
           (if i<147 then
            246169629141 else
            248476154293)) else
          (if i<150 then
           (if i<149 then
            250768001740 else
            253045171482) else
           (if i<151 then
            255307663519 else
            257555477851))) else
         (if i<156 then
          (if i<154 then
           (if i<153 then
            259788614478 else
            262007073401) else
           (if i<155 then
            264210854618 else
            266399958130)) else
          (if i<158 then
           (if i<157 then
            268574383938 else
            270734132040) else
           (if i<159 then
            272879202438 else
            275009595131))))) else
       (if i<176 then
        (if i<168 then
         (if i<164 then
          (if i<162 then
           (if i<161 then
            277125310118 else
            279226251203) else
           (if i<163 then
            281311681561 else
            283381601191)) else
          (if i<166 then
           (if i<165 then
            285436010094 else
            287474908270) else
           (if i<167 then
            289498295719 else
            291506172441))) else
         (if i<172 then
          (if i<170 then
           (if i<169 then
            293498538435 else
            295475393702) else
           (if i<171 then
            297436738242 else
            299382572055)) else
          (if i<174 then
           (if i<173 then
            301312895140 else
            303227707499) else
           (if i<175 then
            305127009130 else
            307010800034)))) else
        (if i<184 then
         (if i<180 then
          (if i<178 then
           (if i<177 then
            308879080210 else
            310731588685) else
           (if i<179 then
            312566326537 else
            314383293765)) else
          (if i<182 then
           (if i<181 then
            316182490370 else
            317963916352) else
           (if i<183 then
            319727571710 else
            321473456445))) else
         (if i<188 then
          (if i<186 then
           (if i<185 then
            323201570556 else
            324911914044) else
           (if i<187 then
            326604486908 else
            328279289150)) else
          (if i<190 then
           (if i<189 then
            329936320767 else
            331575581762) else
           (if i<191 then
            333197072133 else
            334800791880)))))) else
      (if i<224 then
       (if i<208 then
        (if i<200 then
         (if i<196 then
          (if i<194 then
           (if i<193 then
            336386741005 else
            337980008174) else
           (if i<195 then
            339562931871 else
            341135512095)) else
          (if i<198 then
           (if i<197 then
            342697748846 else
            344249642124) else
           (if i<199 then
            345791191930 else
            347322398263))) else
         (if i<204 then
          (if i<202 then
           (if i<201 then
            348843261124 else
            350353780512) else
           (if i<203 then
            351853956427 else
            353343788869)) else
          (if i<206 then
           (if i<205 then
            354823277839 else
            356292423336) else
           (if i<207 then
            357751225360 else
            359199683912)))) else
        (if i<216 then
         (if i<212 then
          (if i<210 then
           (if i<209 then
            360637798991 else
            362091728583) else
           (if i<211 then
            363544708199 else
            364996737838)) else
          (if i<214 then
           (if i<213 then
            366447817501 else
            367897947187) else
           (if i<215 then
            369347126897 else
            370795356631))) else
         (if i<220 then
          (if i<218 then
           (if i<217 then
            372242636388 else
            373688966169) else
           (if i<219 then
            375134345973 else
            376578775801)) else
          (if i<222 then
           (if i<221 then
            378022255652 else
            379464785527) else
           (if i<223 then
            380906365426 else
            382346995348))))) else
       (if i<240 then
        (if i<232 then
         (if i<228 then
          (if i<226 then
           (if i<225 then
            383786675294 else
            385231432974) else
           (if i<227 then
            386680291396 else
            388133250561)) else
          (if i<230 then
           (if i<229 then
            389590310467 else
            391051471116) else
           (if i<231 then
            392516732506 else
            393986094638))) else
         (if i<236 then
          (if i<234 then
           (if i<233 then
            395459557513 else
            396937121129) else
           (if i<235 then
            398418785488 else
            399904550588)) else
          (if i<238 then
           (if i<237 then
            401394416430 else
            402888383015) else
           (if i<239 then
            404386450341 else
            405888618409)))) else
        (if i<248 then
         (if i<244 then
          (if i<242 then
           (if i<241 then
            407394887219 else
            408921917837) else
           (if i<243 then
            410463100474 else
            412018435131)) else
          (if i<246 then
           (if i<245 then
            413587921808 else
            415171560505) else
           (if i<247 then
            416769351221 else
            418381293958))) else
         (if i<252 then
          (if i<250 then
           (if i<249 then
            420007388714 else
            421647635490) else
           (if i<251 then
            423302034287 else
            424970585103)) else
          (if i<254 then
           (if i<253 then
            426653287938 else
            428350142794) else
           (if i<255 then
            430061149670 else
            (if i<256 then
             431786308565 else
             433525619481))))))))) else
    (if i<385 then
     (if i<321 then
      (if i<289 then
       (if i<273 then
        (if i<265 then
         (if i<261 then
          (if i<259 then
           (if i<258 then
            435282637608 else
            437056553907) else
           (if i<260 then
            438847368378 else
            440655081022)) else
          (if i<263 then
           (if i<262 then
            442479691838 else
            444321200826) else
           (if i<264 then
            446179607986 else
            448054913318))) else
         (if i<269 then
          (if i<267 then
           (if i<266 then
            449947116823 else
            451856218499) else
           (if i<268 then
            453782218348 else
            455725116370)) else
          (if i<271 then
           (if i<270 then
            457684912563 else
            459661606929) else
           (if i<272 then
            461655199466 else
            463665690176)))) else
        (if i<281 then
         (if i<277 then
          (if i<275 then
           (if i<274 then
            465670624438 else
            467682842943) else
           (if i<276 then
            469702345690 else
            471729132680)) else
          (if i<279 then
           (if i<278 then
            473763203912 else
            475804559387) else
           (if i<280 then
            477853199104 else
            479909123063))) else
         (if i<285 then
          (if i<283 then
           (if i<282 then
            481972331265 else
            484042823710) else
           (if i<284 then
            486120600397 else
            488205661326)) else
          (if i<287 then
           (if i<286 then
            490298006498 else
            492397635913) else
           (if i<288 then
            494504549570 else
            496618747469))))) else
       (if i<305 then
        (if i<297 then
         (if i<293 then
          (if i<291 then
           (if i<290 then
            498715522140 else
            500808972601) else
           (if i<292 then
            502899098852 else
            504985900892)) else
          (if i<295 then
           (if i<294 then
            507069378723 else
            509149532344) else
           (if i<296 then
            511226361755 else
            513299866956))) else
         (if i<301 then
          (if i<299 then
           (if i<298 then
            515370047946 else
            517436904727) else
           (if i<300 then
            519500437298 else
            521560645659)) else
          (if i<303 then
           (if i<302 then
            523617529810 else
            525671089750) else
           (if i<304 then
            527721325481 else
            529768237002)))) else
        (if i<313 then
         (if i<309 then
          (if i<307 then
           (if i<306 then
            531807856714 else
            533843009553) else
           (if i<308 then
            535873695518 else
            537899914609)) else
          (if i<311 then
           (if i<310 then
            539921666827 else
            541938952171) else
           (if i<312 then
            543951770641 else
            545960122238))) else
         (if i<317 then
          (if i<315 then
           (if i<314 then
            547964006961 else
            549963424810) else
           (if i<316 then
            551958375786 else
            553948859888)) else
          (if i<319 then
           (if i<318 then
            555934877117 else
            557916427472) else
           (if i<320 then
            559893510953 else
            561866127560)))))) else
      (if i<353 then
       (if i<337 then
        (if i<329 then
         (if i<325 then
          (if i<323 then
           (if i<322 then
            563835826501 else
            565800643125) else
           (if i<324 then
            567760577431 else
            569715629420)) else
          (if i<327 then
           (if i<326 then
            571665799092 else
            573611086446) else
           (if i<328 then
            575551491483 else
            577487014203))) else
         (if i<333 then
          (if i<331 then
           (if i<330 then
            579417654606 else
            581343412692) else
           (if i<332 then
            583264288460 else
            585180281911)) else
          (if i<335 then
           (if i<334 then
            587091393045 else
            588997621862) else
           (if i<336 then
            590898968361 else
            592795432543)))) else
        (if i<345 then
         (if i<341 then
          (if i<339 then
           (if i<338 then
            594683914872 else
            596568714451) else
           (if i<340 then
            598449831282 else
            600327265364)) else
          (if i<343 then
           (if i<342 then
            602201016698 else
            604071085283) else
           (if i<344 then
            605937471119 else
            607800174207))) else
         (if i<349 then
          (if i<347 then
           (if i<346 then
            609659194547 else
            611514532137) else
           (if i<348 then
            613366186979 else
            615214159073)) else
          (if i<351 then
           (if i<350 then
            617058448418 else
            618899055014) else
           (if i<352 then
            620735978861 else
            622569219961))))) else
       (if i<369 then
        (if i<361 then
         (if i<357 then
          (if i<355 then
           (if i<354 then
            624395935991 else
            626219352534) else
           (if i<356 then
            628039469590 else
            629856287159)) else
          (if i<359 then
           (if i<358 then
            631669805240 else
            633480023834) else
           (if i<360 then
            635286942941 else
            637090562560))) else
         (if i<365 then
          (if i<363 then
           (if i<362 then
            638890882693 else
            640687903338) else
           (if i<364 then
            642481624496 else
            644272046166)) else
          (if i<367 then
           (if i<366 then
            646059168350 else
            647842991046) else
           (if i<368 then
            649623514254 else
            651400737976)))) else
        (if i<377 then
         (if i<373 then
          (if i<371 then
           (if i<370 then
            653173080001 else
            654942197100) else
           (if i<372 then
            656708089271 else
            658470756515)) else
          (if i<375 then
           (if i<374 then
            660230198832 else
            661986416222) else
           (if i<376 then
            663739408685 else
            665489176221))) else
         (if i<381 then
          (if i<379 then
           (if i<378 then
            667235718829 else
            668979036511) else
           (if i<380 then
            670719129265 else
            672455997092)) else
          (if i<383 then
           (if i<382 then
            674189639992 else
            675920057965) else
           (if i<384 then
            677647251011 else
            679371219130))))))) else
     (if i<449 then
      (if i<417 then
       (if i<401 then
        (if i<393 then
         (if i<389 then
          (if i<387 then
           (if i<386 then
            681089601283 else
            682805396045) else
           (if i<388 then
            684518603417 else
            686229223399)) else
          (if i<391 then
           (if i<390 then
            687937255990 else
            689642701191) else
           (if i<392 then
            691345559001 else
            693045829420))) else
         (if i<397 then
          (if i<395 then
           (if i<394 then
            694743512449 else
            696438608088) else
           (if i<396 then
            698131116336 else
            699821037194)) else
          (if i<399 then
           (if i<398 then
            701508370661 else
            703193116738) else
           (if i<400 then
            704875275424 else
            706554846719)))) else
        (if i<409 then
         (if i<405 then
          (if i<403 then
           (if i<402 then
            708215354653 else
            709863600556) else
           (if i<404 then
            711499584429 else
            713123306271)) else
          (if i<407 then
           (if i<406 then
            714734766083 else
            716333963864) else
           (if i<408 then
            717920899614 else
            719495573334))) else
         (if i<413 then
          (if i<411 then
           (if i<410 then
            721070768596 else
            722669017224) else
           (if i<412 then
            724283562788 else
            725970129104)) else
          (if i<415 then
           (if i<414 then
            727483492672 else
            729076569290) else
           (if i<416 then
            730660588435 else
            732137165910))))) else
       (if i<433 then
        (if i<425 then
         (if i<421 then
          (if i<419 then
           (if i<418 then
            733779449236 else
            735289971946) else
           (if i<420 then
            736798708944 else
            738432616249)) else
          (if i<423 then
           (if i<422 then
            739888218067 else
            741387482352) else
           (if i<424 then
            742917906317 else
            744434575429))) else
         (if i<429 then
          (if i<427 then
           (if i<426 then
            745937154910 else
            747425069579) else
           (if i<428 then
            748912856550 else
            750448458628)) else
          (if i<431 then
           (if i<430 then
            751907703544 else
            753328713328) else
           (if i<432 then
            754821058883 else
            756088705648)))) else
        (if i<441 then
         (if i<437 then
          (if i<435 then
           (if i<434 then
            757724929143 else
            759143867185) else
           (if i<436 then
            760616440620 else
            762056650262)) else
          (if i<439 then
           (if i<438 then
            763485497509 else
            764815777559) else
           (if i<440 then
            766214952621 else
            767595563870))) else
         (if i<445 then
          (if i<443 then
           (if i<442 then
            768957316246 else
            770299571761) else
           (if i<444 then
            771669689172 else
            772994599690)) else
          (if i<447 then
           (if i<446 then
            774326577132 else
            775550763462) else
           (if i<448 then
            776873003767 else
            778520766529)))))) else
      (if i<481 then
       (if i<465 then
        (if i<457 then
         (if i<453 then
          (if i<451 then
           (if i<450 then
            779457984855 else
            780707110043) else
           (if i<452 then
            782076648254 else
            783375801496)) else
          (if i<455 then
           (if i<454 then
            784657023010 else
            785929155505) else
           (if i<456 then
            787681320660 else
            788498297302))) else
         (if i<461 then
          (if i<459 then
           (if i<458 then
            789761781519 else
            791010697067) else
           (if i<460 then
            792244536536 else
            793587259084)) else
          (if i<463 then
           (if i<462 then
            794709330765 else
            795993338822) else
           (if i<464 then
            797217139487 else
            798920900771)))) else
        (if i<473 then
         (if i<469 then
          (if i<467 then
           (if i<466 then
            799583403161 else
            800810675326) else
           (if i<468 then
            801891180345 else
            803218986424)) else
          (if i<471 then
           (if i<470 then
            804300944278 else
            805470721069) else
           (if i<472 then
            806648670116 else
            807815359008))) else
         (if i<477 then
          (if i<475 then
           (if i<474 then
            808970728099 else
            810114694476) else
           (if i<476 then
            811247137761 else
            812477198535)) else
          (if i<479 then
           (if i<478 then
            813508936262 else
            814709790251) else
           (if i<480 then
            815776881651 else
            816723336337))))) else
       (if i<497 then
        (if i<489 then
         (if i<485 then
          (if i<483 then
           (if i<482 then
            818353102468 else
            819110741093) else
           (if i<484 then
            820166407812 else
            821364459922)) else
          (if i<487 then
           (if i<486 then
            822406255900 else
            823498929541) else
           (if i<488 then
            824598267348 else
            825688990302))) else
         (if i<493 then
          (if i<491 then
           (if i<490 then
            826771052429 else
            828313054434) else
           (if i<492 then
            828908905106 else
            830537193944)) else
          (if i<495 then
           (if i<494 then
            831087447098 else
            832050158884) else
           (if i<496 then
            833136642921 else
            834088741294)))) else
        (if i<505 then
         (if i<501 then
          (if i<499 then
           (if i<498 then
            835227291692 else
            836242530458) else
           (if i<500 then
            837363044376 else
            838370220499)) else
          (if i<503 then
           (if i<502 then
            839472375790 else
            840471489270) else
           (if i<504 then
            841512048922 else
            842545755288))) else
         (if i<509 then
          (if i<507 then
           (if i<506 then
            843572459454 else
            844591954573) else
           (if i<508 then
            845603940730 else
            846607948158)) else
          (if i<511 then
           (if i<510 then
            847630016207 else
            848596879116) else
           (if i<512 then
            849559710704 else
            (if i<513 then
             850518510970 else
             851533251198))))))))))

def record : Slate where
  X j := if j then xInlet else xOcean
  Y j := if j then yInlet else yOcean
  rawH j := if j then 1753921047436 else 3521260275982
  rawV j := if j then 8161367099468 else 4027400943732
  z := 8398437500
  S := 1000000000000
  D := 80000000000
  n := 26
  lengths := lengths
  bound j := if j then limitInlet else limitOcean
  R j := if j then 1230535000000 else 2267906000000
  T j := if j then 5236317000000 else 2683913000000
  M j := if j then 9525101000000 else 5311976000000
  Q j := if j then 2651500000000 else 257100000000
  F := driftTable

private theorem checks0 : every record.testX 33 = true := by decide +kernel

private theorem checks1 : every record.testX 65 = true :=
  join_tests (l:=32) checks0 (by decide +kernel)

private theorem checks2 : every record.testX 97 = true :=
  join_tests (l:=32) checks1 (by decide +kernel)

private theorem checks3 : every record.testX 129 = true :=
  join_tests (l:=32) checks2 (by decide +kernel)

private theorem checks4 : every record.testX 161 = true :=
  join_tests (l:=32) checks3 (by decide +kernel)

private theorem checks5 : every record.testX 193 = true :=
  join_tests (l:=32) checks4 (by decide +kernel)

private theorem checks6 : every record.testX 225 = true :=
  join_tests (l:=32) checks5 (by decide +kernel)

private theorem checks7 : every record.testX 257 = true :=
  join_tests (l:=32) checks6 (by decide +kernel)

private theorem checks8 : every record.testX 289 = true :=
  join_tests (l:=32) checks7 (by decide +kernel)

private theorem checks9 : every record.testX 321 = true :=
  join_tests (l:=32) checks8 (by decide +kernel)

private theorem checks10 : every record.testX 353 = true :=
  join_tests (l:=32) checks9 (by decide +kernel)

private theorem checks11 : every record.testX 385 = true :=
  join_tests (l:=32) checks10 (by decide +kernel)

private theorem checks12 : every record.testX 417 = true :=
  join_tests (l:=32) checks11 (by decide +kernel)

private theorem checks13 : every record.testX 449 = true :=
  join_tests (l:=32) checks12 (by decide +kernel)

private theorem checks14 : every record.testX 481 = true :=
  join_tests (l:=32) checks13 (by decide +kernel)

private theorem checks15 : every record.testX 513 = true :=
  join_tests (l:=32) checks14 (by decide +kernel)

theorem valid : record.plan.Valid record.pressure :=
  record.valid (by decide) (by decide) (by decide) (by decide) checks15

theorem lower_term : intercept record.plan = 24672648567/1250000000 := by
  norm_num [intercept, Fintype.sum_bool, record, Slate.plan, xInlet, xOcean,
    yInlet, yOcean, Finset.sum_range_succ, startAt]

theorem slope_term : rise record.plan = 845774181/40000000000 := by
  norm_num [rise, Fintype.sum_bool, record, Slate.plan, xInlet, xOcean,
    yInlet, yOcean, Finset.sum_range_succ]

theorem range_bound (x : ℕ) (hx : x ≤ 2*43) : |drift 128 80 (5077+x)| ≤ record.plan.z := by
  change |drift 128 80 (5077+x)| ≤ (8398437500:ℝ)/1000000000000
  have hh : (x:ℝ) ≤ 2*43 := by exact_mod_cast hx
  norm_num [drift,abs_le]
  constructor <;> linarith only [hh,Nat.cast_nonneg (α:=ℝ) x]

end Kasumi.Grid.Deep.Tide.Chart
#print axioms Kasumi.Grid.Deep.Tide.Chart.valid
#print axioms Kasumi.Grid.Deep.Tide.Chart.lower_term
#print axioms Kasumi.Grid.Deep.Tide.Chart.slope_term
#print axioms Kasumi.Grid.Deep.Tide.Chart.range_bound

import ExtraLowerValid

-- Reproduced by scratch/extra-lower/emit.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Extra.Example
open Large Large.Cert

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

def xInner (i : ℕ) : ℕ :=
    if i=4 then 99425480 else
    if i=5 then 135649663 else
    if i=6 then 160853175 else
    if i=7 then 154413447 else
    0

def limitInner (i : ℕ) : ℕ :=
    if i=0 then 6442565500000 else
    if i=1 then 8471117700000 else
    if i=2 then 9411510600000 else
    if i=3 then 10306932600000 else
    if i=4 then 11159477200000 else
    if i=5 then 11970674500000 else
    if i=6 then 12741649700000 else
    if i=7 then 13473233100000 else
    if i=8 then 14166036500000 else
    if i=9 then 14820508200000 else
    if i=10 then 15436974700000 else
    if i=11 then 16015671600000 else
    if i=12 then 16556767000000 else
    if i=13 then 17060378500000 else
    if i=14 then 17526586500000 else
    if i=15 then 17955444100000 else
    if i=16 then 18346985300000 else
    if i=17 then 18701230000000 else
    if i=18 then 19018188900000 else
    if i=19 then 19297866400000 else
    if i=20 then 19540262700000 else
    if i=21 then 19745375800000 else
    if i=22 then 19913202400000 else
    if i=23 then 20043738900000 else
    if i=24 then 20136981900000 else
    if i=25 then 20192928900000 else
    if i=26 then 20211578000000 else
    0

def xOuter (i : ℕ) : ℕ :=
    if i=1 then 361899228 else
    if i=2 then 306122696 else
    if i=3 then 234133154 else
    if i=4 then 151114120 else
    if i=5 then 80546226 else
    if i=6 then 28010299 else
    0

def limitOuter (i : ℕ) : ℕ :=
    if i=0 then 13714762700000 else
    if i=1 then 17562610900000 else
    if i=2 then 19258103600000 else
    if i=3 then 20834897900000 else
    if i=4 then 22308730200000 else
    if i=5 then 23689017700000 else
    if i=6 then 24982270000000 else
    if i=7 then 26193838500000 else
    if i=8 then 27328271900000 else
    if i=9 then 28389234800000 else
    if i=10 then 29379582000000 else
    if i=11 then 30301623800000 else
    if i=12 then 31157315800000 else
    if i=13 then 31948334800000 else
    if i=14 then 32676113100000 else
    if i=15 then 33341872100000 else
    if i=16 then 33946663000000 else
    if i=17 then 34491396800000 else
    if i=18 then 34976861000000 else
    if i=19 then 35403731600000 else
    if i=20 then 35772584300000 else
    if i=21 then 36083903500000 else
    if i=22 then 36338089500000 else
    if i=23 then 36535463700000 else
    if i=24 then 36676271900000 else
    if i=25 then 36760687900000 else
    if i=26 then 36788815200000 else
    0

def lengths (i : ℕ) : ℕ :=
    if i=0 then 5 else
    if i=1 then 7 else
    if i=2 then 8 else
    if i=3 then 9 else
    if i=4 then 10 else
    if i=5 then 11 else
    if i=6 then 12 else
    if i=7 then 13 else
    if i=8 then 14 else
    if i=9 then 15 else
    if i=10 then 16 else
    if i=11 then 17 else
    if i=12 then 18 else
    if i=13 then 19 else
    if i=14 then 20 else
    if i=15 then 21 else
    if i=16 then 22 else
    if i=17 then 23 else
    if i=18 then 24 else
    if i=19 then 25 else
    if i=20 then 26 else
    if i=21 then 27 else
    if i=22 then 28 else
    if i=23 then 29 else
    if i=24 then 30 else
    if i=25 then 31 else
    if i=26 then 32 else
    0

def atlas : Atlas where
  X j := if j then xInner else xOuter
  Y k := if k=0 ∨ 8≤k then 0 else 1
  R j := if j then 1609386400000 else 3522871300000
  T j := if j then 8176037100000 else 3902835600000
  z := 9033203125
  e := 875000000000
  g := 49437500000000
  S := 1000000000000
  D := 64000000000
  E := 128
  n := 27
  lengths := lengths
  limit j := if j then limitInner else limitOuter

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
          0 else
          (if i<30 then
           (if i<29 then
            41659522 else
            172970426) else
           (if i<31 then
            393932710 else
            704546375))))) else
       (if i<48 then
        (if i<40 then
         (if i<36 then
          (if i<34 then
           (if i<33 then
            1104811422 else
            1594727849) else
           (if i<35 then
            2174295657 else
            2843514846)) else
          (if i<38 then
           (if i<37 then
            3602385416 else
            4450907367) else
           (if i<39 then
            5389080698 else
            6416905411))) else
         (if i<44 then
          (if i<42 then
           (if i<41 then
            7534381505 else
            8741508979) else
           (if i<43 then
            10038287835 else
            11424718072)) else
          (if i<46 then
           (if i<45 then
            12900799689 else
            14466532687) else
           (if i<47 then
            16121917067 else
            17866952827)))) else
        (if i<56 then
         (if i<52 then
          (if i<50 then
           (if i<49 then
            19701639968 else
            21625978490) else
           (if i<51 then
            23639968393 else
            25743609677)) else
          (if i<54 then
           (if i<53 then
            27936902342 else
            30219846388) else
           (if i<55 then
            32592441815 else
            35054688623))) else
         (if i<60 then
          (if i<58 then
           (if i<57 then
            37606586812 else
            40248136381) else
           (if i<59 then
            42979337332 else
            45800189663)) else
          (if i<62 then
           (if i<61 then
            48710693376 else
            51710848469) else
           (if i<63 then
            54800654944 else
            57980112799)))))) else
      (if i<96 then
       (if i<80 then
        (if i<72 then
         (if i<68 then
          (if i<66 then
           (if i<65 then
            61249222035 else
            64453881230) else
           (if i<67 then
            67644723199 else
            70821747944)) else
          (if i<70 then
           (if i<69 then
            73984955463 else
            77134345757) else
           (if i<71 then
            80269918827 else
            83391674670))) else
         (if i<76 then
          (if i<74 then
           (if i<73 then
            86499613289 else
            89593734683) else
           (if i<75 then
            92674038852 else
            95740525795)) else
          (if i<78 then
           (if i<77 then
            98793195513 else
            101832048007) else
           (if i<79 then
            104857083275 else
            107868301318)))) else
        (if i<88 then
         (if i<84 then
          (if i<82 then
           (if i<81 then
            110865702136 else
            113849285728) else
           (if i<83 then
            116819052096 else
            119775001238)) else
          (if i<86 then
           (if i<85 then
            122717133156 else
            125645447848) else
           (if i<87 then
            128559945315 else
            131460625557))) else
         (if i<92 then
          (if i<90 then
           (if i<89 then
            134347488574 else
            137220534366) else
           (if i<91 then
            140079762933 else
            142925174274)) else
          (if i<94 then
           (if i<93 then
            145756768391 else
            148574545282) else
           (if i<95 then
            151378504948 else
            154168647389))))) else
       (if i<112 then
        (if i<104 then
         (if i<100 then
          (if i<98 then
           (if i<97 then
            156944972605 else
            159707480596) else
           (if i<99 then
            162456171362 else
            165191044902)) else
          (if i<102 then
           (if i<101 then
            167912101218 else
            170619340308) else
           (if i<103 then
            173312762173 else
            175992366813))) else
         (if i<108 then
          (if i<106 then
           (if i<105 then
            178658154228 else
            181310124418) else
           (if i<107 then
            183948277383 else
            186572613122)) else
          (if i<110 then
           (if i<109 then
            189183131637 else
            191779832926) else
           (if i<111 then
            194362716991 else
            196931783830)))) else
        (if i<120 then
         (if i<116 then
          (if i<114 then
           (if i<113 then
            199487033444 else
            202028465833) else
           (if i<115 then
            204556080996 else
            207069878935)) else
          (if i<118 then
           (if i<117 then
            209569859649 else
            212056023137) else
           (if i<119 then
            214528369400 else
            216986898438))) else
         (if i<124 then
          (if i<122 then
           (if i<121 then
            219431610251 else
            221862504839) else
           (if i<123 then
            224279582202 else
            226682842340)) else
          (if i<126 then
           (if i<125 then
            229072285252 else
            231447910940) else
           (if i<127 then
            233809719402 else
            236157710639))))))) else
     (if i<192 then
      (if i<160 then
       (if i<144 then
        (if i<136 then
         (if i<132 then
          (if i<130 then
           (if i<129 then
            238491884652 else
            240810906714) else
           (if i<131 then
            243112095187 else
            245395450072)) else
          (if i<134 then
           (if i<133 then
            247660971369 else
            249908659078) else
           (if i<135 then
            252138513198 else
            254350533729))) else
         (if i<140 then
          (if i<138 then
           (if i<137 then
            256544720672 else
            258721074027) else
           (if i<139 then
            260879593793 else
            263020279971)) else
          (if i<142 then
           (if i<141 then
            265143132560 else
            267248151561) else
           (if i<143 then
            269335336973 else
            271404688797)))) else
        (if i<152 then
         (if i<148 then
          (if i<146 then
           (if i<145 then
            273456207033 else
            275489891680) else
           (if i<147 then
            277505742739 else
            279503760209)) else
          (if i<150 then
           (if i<149 then
            281483944091 else
            283446294384) else
           (if i<151 then
            285390811089 else
            287317494206))) else
         (if i<156 then
          (if i<154 then
           (if i<153 then
            289226343734 else
            291117359674) else
           (if i<155 then
            292990542025 else
            294845890788)) else
          (if i<158 then
           (if i<157 then
            296683405962 else
            298503087548) else
           (if i<159 then
            300304935546 else
            302088949955))))) else
       (if i<176 then
        (if i<168 then
         (if i<164 then
          (if i<162 then
           (if i<161 then
            303855130776 else
            305603478008) else
           (if i<163 then
            307333991652 else
            309046671707)) else
          (if i<166 then
           (if i<165 then
            310741518174 else
            312418531053) else
           (if i<167 then
            314077710343 else
            315719056044))) else
         (if i<172 then
          (if i<170 then
           (if i<169 then
            317342568158 else
            318948246682) else
           (if i<171 then
            320536091619 else
            322106102967)) else
          (if i<174 then
           (if i<173 then
            323658280726 else
            325192624897) else
           (if i<175 then
            326709135480 else
            328207812474)))) else
        (if i<184 then
         (if i<180 then
          (if i<178 then
           (if i<177 then
            329688655880 else
            331151665697) else
           (if i<179 then
            332596841926 else
            334024184567)) else
          (if i<182 then
           (if i<181 then
            335433693619 else
            336825369082) else
           (if i<183 then
            338199210958 else
            339555219244))) else
         (if i<188 then
          (if i<186 then
           (if i<185 then
            340893393943 else
            342213735052) else
           (if i<187 then
            343516242574 else
            344800916507)) else
          (if i<190 then
           (if i<189 then
            346067756852 else
            347316763608) else
           (if i<191 then
            348547936775 else
            349761276355)))))) else
      (if i<224 then
       (if i<208 then
        (if i<200 then
         (if i<196 then
          (if i<194 then
           (if i<193 then
            350956782346 else
            352193484539) else
           (if i<195 then
            353446087176 else
            354714590257)) else
          (if i<198 then
           (if i<197 then
            355998993780 else
            357299297747) else
           (if i<199 then
            358615502158 else
            359947607011))) else
         (if i<204 then
          (if i<202 then
           (if i<201 then
            361295612308 else
            362659518049) else
           (if i<203 then
            364039324233 else
            365435030860)) else
          (if i<206 then
           (if i<205 then
            366846637930 else
            368274145444) else
           (if i<207 then
            369717553401 else
            371176861802)))) else
        (if i<216 then
         (if i<212 then
          (if i<210 then
           (if i<209 then
            372652070646 else
            374143179933) else
           (if i<211 then
            375650189664 else
            377173099838)) else
          (if i<214 then
           (if i<213 then
            378711910455 else
            380266621516) else
           (if i<215 then
            381837233020 else
            383423744967))) else
         (if i<220 then
          (if i<218 then
           (if i<217 then
            385026157358 else
            386644470192) else
           (if i<219 then
            388278683469 else
            389928797190)) else
          (if i<222 then
           (if i<221 then
            391594811354 else
            393276725962) else
           (if i<223 then
            394974541012 else
            396688256507))))) else
       (if i<240 then
        (if i<232 then
         (if i<228 then
          (if i<226 then
           (if i<225 then
            398417872444 else
            400163388825) else
           (if i<227 then
            401924805649 else
            403702122917)) else
          (if i<230 then
           (if i<229 then
            405495340628 else
            407304458782) else
           (if i<231 then
            409129477380 else
            410970396421))) else
         (if i<236 then
          (if i<234 then
           (if i<233 then
            412827215905 else
            414699935833) else
           (if i<235 then
            416588556204 else
            418493077018)) else
          (if i<238 then
           (if i<237 then
            420413498276 else
            422349819977) else
           (if i<239 then
            424302042122 else
            426270164709)))) else
        (if i<248 then
         (if i<244 then
          (if i<242 then
           (if i<241 then
            428254187741 else
            430254111215) else
           (if i<243 then
            432269935133 else
            434301659494)) else
          (if i<246 then
           (if i<245 then
            436349284299 else
            438412809547) else
           (if i<247 then
            440492235238 else
            442587561373))) else
         (if i<252 then
          (if i<250 then
           (if i<249 then
            444698787951 else
            446825914972) else
           (if i<251 then
            448968942437 else
            451127870345)) else
          (if i<254 then
           (if i<253 then
            453302698696 else
            455493427491) else
           (if i<255 then
            457700056729 else
            (if i<256 then
             459922586410 else
             462161016535))))))))) else
    (if i<385 then
     (if i<321 then
      (if i<289 then
       (if i<273 then
        (if i<265 then
         (if i<261 then
          (if i<259 then
           (if i<258 then
            464378271782 else
            466591331570) else
           (if i<260 then
            468800195900 else
            471004864772)) else
          (if i<263 then
           (if i<262 then
            473205338185 else
            475401616140) else
           (if i<264 then
            477593698637 else
            479781585676))) else
         (if i<269 then
          (if i<267 then
           (if i<266 then
            481965277256 else
            484144773378) else
           (if i<268 then
            486320074042 else
            488491179247)) else
          (if i<271 then
           (if i<270 then
            490658088995 else
            492820803283) else
           (if i<272 then
            494979322114 else
            497133645486)))) else
        (if i<281 then
         (if i<277 then
          (if i<275 then
           (if i<274 then
            499283773400 else
            501429705856) else
           (if i<276 then
            503571442854 else
            505708984393)) else
          (if i<279 then
           (if i<278 then
            507842330474 else
            509971481097) else
           (if i<280 then
            512096436261 else
            514217195967))) else
         (if i<285 then
          (if i<283 then
           (if i<282 then
            516333760215 else
            518446129004) else
           (if i<284 then
            520554302336 else
            522658280208)) else
          (if i<287 then
           (if i<286 then
            524758062623 else
            526853649580) else
           (if i<288 then
            528945041078 else
            531032237118))))) else
       (if i<305 then
        (if i<297 then
         (if i<293 then
          (if i<291 then
           (if i<290 then
            533115237699 else
            535194042822) else
           (if i<292 then
            537268652487 else
            539339066694)) else
          (if i<295 then
           (if i<294 then
            541405285442 else
            543467308733) else
           (if i<296 then
            545525136564 else
            547578768938))) else
         (if i<301 then
          (if i<299 then
           (if i<298 then
            549628205853 else
            551673447310) else
           (if i<300 then
            553714493309 else
            555751343849)) else
          (if i<303 then
           (if i<302 then
            557783998932 else
            559812458556) else
           (if i<304 then
            561836722721 else
            563856791428)))) else
        (if i<313 then
         (if i<309 then
          (if i<307 then
           (if i<306 then
            565872664678 else
            567884342468) else
           (if i<308 then
            569891824801 else
            571895111675)) else
          (if i<311 then
           (if i<310 then
            573894203091 else
            575889099048) else
           (if i<312 then
            577879799548 else
            579866304589))) else
         (if i<317 then
          (if i<315 then
           (if i<314 then
            581848614172 else
            583826728296) else
           (if i<316 then
            585800646962 else
            587770370170)) else
          (if i<319 then
           (if i<318 then
            589735897920 else
            591697230211) else
           (if i<320 then
            593654367044 else
            595607308419)))))) else
      (if i<353 then
       (if i<337 then
        (if i<329 then
         (if i<325 then
          (if i<323 then
           (if i<322 then
            597550895090 else
            599490711212) else
           (if i<324 then
            601426756786 else
            603359031812)) else
          (if i<327 then
           (if i<326 then
            605287536289 else
            607212270218) else
           (if i<328 then
            609133233599 else
            611050426431))) else
         (if i<333 then
          (if i<331 then
           (if i<330 then
            612963848715 else
            614873500450) else
           (if i<332 then
            616779381637 else
            618681492276)) else
          (if i<335 then
           (if i<334 then
            620579832366 else
            622474401908) else
           (if i<336 then
            624365200902 else
            626252229347)))) else
        (if i<345 then
         (if i<341 then
          (if i<339 then
           (if i<338 then
            628135487244 else
            630014974593) else
           (if i<340 then
            631890691393 else
            633762637645)) else
          (if i<343 then
           (if i<342 then
            635630813348 else
            637495218503) else
           (if i<344 then
            639355853110 else
            641212717169))) else
         (if i<349 then
          (if i<347 then
           (if i<346 then
            643065810679 else
            644915133640) else
           (if i<348 then
            646760686054 else
            648602467918)) else
          (if i<351 then
           (if i<350 then
            650440479235 else
            652274720003) else
           (if i<352 then
            654105190223 else
            655931889894))))) else
       (if i<369 then
        (if i<361 then
         (if i<357 then
          (if i<355 then
           (if i<354 then
            657754819018 else
            659573977592) else
           (if i<356 then
            661389365619 else
            663200983097)) else
          (if i<359 then
           (if i<358 then
            665008830026 else
            666812906408) else
           (if i<360 then
            668613212241 else
            670409747525))) else
         (if i<365 then
          (if i<363 then
           (if i<362 then
            672202512261 else
            673991506449) else
           (if i<364 then
            675776730089 else
            677558183180)) else
          (if i<367 then
           (if i<366 then
            679335865723 else
            681109777717) else
           (if i<368 then
            682879919163 else
            684646290061)))) else
        (if i<377 then
         (if i<373 then
          (if i<371 then
           (if i<370 then
            686408890410 else
            688167720211) else
           (if i<372 then
            689922779463 else
            691674068168)) else
          (if i<375 then
           (if i<374 then
            693421586323 else
            695165333931) else
           (if i<376 then
            696905310990 else
            698641517501))) else
         (if i<381 then
          (if i<379 then
           (if i<378 then
            700373953463 else
            702102618877) else
           (if i<380 then
            703827513743 else
            705548638060)) else
          (if i<383 then
           (if i<382 then
            707265991829 else
            708979575050) else
           (if i<384 then
            710689387722 else
            712395429846))))))) else
     (if i<449 then
      (if i<417 then
       (if i<401 then
        (if i<393 then
         (if i<389 then
          (if i<387 then
           (if i<386 then
            714083685091 else
            715762639592) else
           (if i<388 then
            717432293350 else
            719092646364)) else
          (if i<391 then
           (if i<390 then
            720743698634 else
            722385450161) else
           (if i<392 then
            724017900944 else
            725641050983))) else
         (if i<397 then
          (if i<395 then
           (if i<394 then
            727254900278 else
            728859448830) else
           (if i<396 then
            730454696638 else
            732040643702)) else
          (if i<399 then
           (if i<398 then
            733617290023 else
            735184635599) else
           (if i<400 then
            736742680432 else
            738291424522)))) else
        (if i<409 then
         (if i<405 then
          (if i<403 then
           (if i<402 then
            739830867868 else
            741361010469) else
           (if i<404 then
            742881852328 else
            744393393442)) else
          (if i<407 then
           (if i<406 then
            745895633813 else
            747388573440) else
           (if i<408 then
            748872212323 else
            750346550463))) else
         (if i<413 then
          (if i<411 then
           (if i<410 then
            751811587859 else
            753267324511) else
           (if i<412 then
            754713760420 else
            756150895584)) else
          (if i<415 then
           (if i<414 then
            757578730006 else
            758997263683) else
           (if i<416 then
            760406496617 else
            761806428806))))) else
       (if i<433 then
        (if i<425 then
         (if i<421 then
          (if i<419 then
           (if i<418 then
            763197060253 else
            764578390955) else
           (if i<420 then
            765950420914 else
            767313150129)) else
          (if i<423 then
           (if i<422 then
            768666578600 else
            770010706328) else
           (if i<424 then
            771345533312 else
            772671059552))) else
         (if i<429 then
          (if i<427 then
           (if i<426 then
            774100087388 else
            775598769134) else
           (if i<428 then
            777086771830 else
            778564028691)) else
          (if i<431 then
           (if i<430 then
            780030462468 else
            781485983177) else
           (if i<432 then
            782930484994 else
            784363843635)))) else
        (if i<441 then
         (if i<437 then
          (if i<435 then
           (if i<434 then
            785785913631 else
            787196522512) else
           (if i<436 then
            788595456562 else
            789982440954)) else
          (if i<439 then
           (if i<438 then
            791357133631 else
            792719130318) else
           (if i<440 then
            794067937313 else
            795402842033))) else
         (if i<445 then
          (if i<443 then
           (if i<442 then
            796722661501 else
            798145519405) else
           (if i<444 then
            799309478785 else
            800779120750)) else
          (if i<447 then
           (if i<446 then
            801931734511 else
            803078675464) else
           (if i<448 then
            804219943608 else
            805385601917)))))) else
      (if i<481 then
       (if i<465 then
        (if i<457 then
         (if i<453 then
          (if i<451 then
           (if i<450 then
            807055735462 else
            808730505065) else
           (if i<452 then
            810379847749 else
            812003763517)) else
          (if i<455 then
           (if i<454 then
            812957107153 else
            814530169086) else
           (if i<456 then
            815599194554 else
            816852388088))) else
         (if i<461 then
          (if i<459 then
           (if i<458 then
            818062071080 else
            819229085366) else
           (if i<460 then
            820354046226 else
            821437406124)) else
          (if i<463 then
           (if i<462 then
            822479498939 else
            823480570687) else
           (if i<464 then
            824440801637 else
            825360323082)))) else
        (if i<473 then
         (if i<469 then
          (if i<467 then
           (if i<466 then
            826239229760 else
            827077589268) else
           (if i<468 then
            827875448894 else
            828632840969)) else
          (if i<471 then
           (if i<470 then
            829349786845 else
            830026300195) else
           (if i<472 then
            830662389020 else
            831277634694))) else
         (if i<477 then
          (if i<475 then
           (if i<474 then
            832095439454 else
            832891449714) else
           (if i<476 then
            833665665474 else
            834418086733)) else
          (if i<479 then
           (if i<478 then
            835148713491 else
            835857545749) else
           (if i<480 then
            836544583506 else
            837209826763))))) else
       (if i<497 then
        (if i<489 then
         (if i<485 then
          (if i<483 then
           (if i<482 then
            837853275519 else
            838474929774) else
           (if i<484 then
            839074789529 else
            839652854784)) else
          (if i<487 then
           (if i<486 then
            840209125537 else
            840743601791) else
           (if i<488 then
            841256283543 else
            841747170795))) else
         (if i<493 then
          (if i<491 then
           (if i<490 then
            842216263547 else
            842663561798) else
           (if i<492 then
            843089065548 else
            843492774798)) else
          (if i<495 then
           (if i<494 then
            843874689547 else
            844234809796) else
           (if i<496 then
            844573135544 else
            844889666792)))) else
        (if i<505 then
         (if i<501 then
          (if i<499 then
           (if i<498 then
            845184403539 else
            845457345785) else
           (if i<500 then
            845708493531 else
            845937846776)) else
          (if i<503 then
           (if i<502 then
            846145405521 else
            846331169765) else
           (if i<504 then
            846495139508 else
            846637314751))) else
         (if i<509 then
          (if i<507 then
           (if i<506 then
            846757695494 else
            846856281736) else
           (if i<508 then
            846933073477 else
            846988070718)) else
          (if i<511 then
           (if i<510 then
            847021273458 else
            847032681697) else
           847022295436))))))))

def record : Ledger where
  A := atlas
  R j := if j then 1178197000000 else 2403695000000
  T j := if j then 5711057000000 else 2697776000000
  M j := if j then 5975430320000 else 4186614930000
  F := driftTable

theorem path : atlas.B 64 512 = 14026076061696 := by decide +kernel

theorem checked : record.Checked where
  S := by decide
  D := by decide
  Y := by decide
  z := by decide
  rim := by
    funext k
    change (((if k=0 ∨ 8≤k then 0 else 1):ℕ):ℝ)/((128:ℕ):ℝ) = Rim.Y k
    by_cases t : k=0 ∨ 8≤k <;> simp [Rim.Y,t]
  eta := by change ((875000000000:ℕ):ℝ)/((1000000000000:ℕ):ℝ) = 7/8; norm_num
  X0 := by intro j; cases j <;> decide
  X8 := by intro j; cases j <;> decide
  F0 := by decide
  last := by decide +kernel
  scanY := by decide +kernel
  scanX := by decide +kernel

theorem valid : record.design.Valid := record.valid checked

end Kasumi.Grid.Extra.Example
#print axioms Kasumi.Grid.Extra.Example.path
#print axioms Kasumi.Grid.Extra.Example.valid

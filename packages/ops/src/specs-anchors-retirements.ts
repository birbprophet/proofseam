export interface RetirementRange {
  readonly from: number;
  readonly to: number;
}
export type Retirement =
  | {
      readonly suite: string;
      readonly from: number;
      readonly to: number;
      readonly digest: string;
    }
  | {
      readonly suite: string;
      readonly ranges: ReadonlyArray<RetirementRange>;
      readonly digest: string;
    };
export const APPROVED_RETIREMENTS: ReadonlyArray<Retirement> = [
  {
    suite: "mbt packages/ops/src/contract-lock-self.mbt.test.ts",
    from: 25,
    to: 28,
    digest:
      "sha256:c47c518076505e29286a1c9e4cb4b51424bd434435e1969f5a42f5daa5d024be",
  },
  {
    suite: "mbt packages/ops/src/specs-anchors.mbt.test.ts",
    from: 39,
    to: 46,
    digest:
      "sha256:4eeda6b1bab2be97791dd23c93ac23fec93654db516abab13bc42c17ef3a6ebf",
  },
  {
    suite: "mbt packages/ops/src/kcheck-gate.mbt.test.ts",
    from: 0,
    to: 24,
    digest:
      "sha256:f6f927abb349f6c98239d13f5413f5b6d04a207699ef885b32b2a9842f1287d2",
  },
  {
    suite: "mbt packages/core/src/realize/counterexample-replay.mbt.test.ts",
    from: 0,
    to: 6,
    digest:
      "sha256:16d4bd4858287a08433d7e9691a86e36a25da2feb5681539167d254b1e64e577",
  },
  {
    suite: "mbt packages/core/src/witness/transcript-binding.mbt.test.ts",
    from: 0,
    to: 6,
    digest:
      "sha256:972227f4f32b5e2950fdcaf1c22af4316c1c94e7911505f15b99b3016fd0c296",
  },
  {
    suite: "mbt packages/core/src/verifier/zygote-staging.mbt.test.ts",
    from: 0,
    to: 5,
    digest:
      "sha256:74ca8cdfb0bb9c9d14c66a1962a5df671400efa6479911c2b8ad602806c7414f",
  },
  {
    suite: "mbt packages/core/src/verifier/lean-ts-conformance.mbt.test.ts",
    from: 4,
    to: 6,
    digest:
      "sha256:84385acdff8d1c1331a6b13758bdafe8d441ffa57a50f0c59cecfaf30e094a88",
  },
  {
    suite: "mbt packages/core/src/realize/proc-staging.mbt.test.ts",
    from: 10,
    to: 11,
    digest:
      "sha256:05167a5dc6ae60b8df55704ce9fd56c3bfdf0a378f0505e787ea7071546eab4f",
  },
  {
    suite: "mbt packages/cli/src/check-math-paths.mbt.test.ts",
    from: 7,
    to: 9,
    digest:
      "sha256:bfcacd175be11c5b5989b74b26200d4fae87e181063aa180e5adec8f66c5e95f",
  },
  {
    suite: "mbt packages/ops/src/kcheck-realize-2.mbt.test.ts",
    from: 5,
    to: 6,
    digest:
      "sha256:515d98a1ccb0ab79217ed2ee652bc3f47041d44346eea9e7271c7a8885cde674",
  },
  {
    suite: "mbt packages/ops/src/kcheck-realize-3.mbt.test.ts",
    from: 9,
    to: 10,
    digest:
      "sha256:39945df1698cdb8f025de9fd3500b95a6afa9551090f82fb1e5da3ea1fd07a62",
  },
  {
    suite: "mbt packages/ops/src/kcheck-realize-4.mbt.test.ts",
    from: 9,
    to: 10,
    digest:
      "sha256:bfb62558b88b7a9fdbc1fd6e2453ffe262b39db865b04957a40f46b7212e9c7f",
  },
  {
    suite: "mbt packages/ops/src/kcheck-realize-5.mbt.test.ts",
    from: 5,
    to: 6,
    digest:
      "sha256:94d77fd98da6393f644a9cb1adaedeb6ffedf24bb2580ab389a6704dc644ea79",
  },
  {
    suite: "mbt packages/ops/src/kcheck-realize-6.mbt.test.ts",
    from: 5,
    to: 6,
    digest:
      "sha256:10e20ff9691a1a33bc33b16906995f88e371bdffbfbf36996b9f273037c5583e",
  },
  {
    suite: "mbt packages/ops/src/driver-catch-guard-3.mbt.test.ts",
    from: 21,
    to: 22,
    digest:
      "sha256:aab36c7d3d5760f3fb131ed7ad4c70f02e57bca6a0f5b78b97a9b9205fe555a8",
  },
  {
    suite: "mbt packages/ops/src/driver-catch-guard-2.mbt.test.ts",
    ranges: [
      { from: 0, to: 1 },
      { from: 15, to: 19 },
    ],
    digest:
      "sha256:c3a072e3540744761660586a9ffc50d9f88670a7c5ec65f45c60037dee8b70bb",
  },
  {
    suite: "mbt packages/ops/src/driver-catch-guard-4.mbt.test.ts",
    ranges: [
      { from: 16, to: 17 },
      { from: 21, to: 22 },
    ],
    digest:
      "sha256:b9e48ba4708bf9cd1071ea44ffee37956283dcee078380cc37c9b86a8d898947",
  },
  {
    suite: "mbt packages/ops/src/eager-import-guard.mbt.test.ts",
    from: 52,
    to: 53,
    digest:
      "sha256:bb3a8fcffe16c9eda4910152057dc8676dbc04292a67c48ec3106f0485c3ecce",
  },
  {
    suite: "mbt packages/core/src/verifier/meta-compare-2.mbt.test.ts",
    from: 1,
    to: 3,
    digest:
      "sha256:a41b4a309a0ccb45e40ffe67268dc03de9732d62d4f0ad67c62357f84e9ed4d9",
  },
  {
    suite: "mbt packages/cli/src/policy-check-integration.mbt.test.ts",
    from: 1,
    to: 2,
    digest:
      "sha256:31b21713df0bdaa7845198b5da5ea84092b98807bc9da93866585a6f6df4e8c9",
  },
  {
    suite:
      "mbt packages/core/src/verifier/kcheck-conformance-mutants.mbt.test.ts",
    from: 5,
    to: 10,
    digest:
      "sha256:6312633994507734b6ff3aa279ca014f80101af345b2aae56f7421db995baa1e",
  },
  {
    suite: "mbt packages/core/src/verifier/choice-target.mbt.test.ts",
    from: 2,
    to: 4,
    digest:
      "sha256:4ff7eed033af35d2854e25c7f55f2a194f7d99d2d9813c03c956e6d9f5336ef7",
  },
  {
    suite: "mbt packages/core/src/verifier/axiom-closure.mbt.test.ts",
    from: 2,
    to: 4,
    digest:
      "sha256:00034756f1eb545acc86451bfca689af6217626e13c6d5ed66a3248ba72947fa",
  },
  {
    suite: "mbt packages/core/src/verifier/olean-reuse.mbt.test.ts",
    from: 2,
    to: 3,
    digest:
      "sha256:d3ed81b763be54b224c882ba40c1f606002522292646e5c8fa7faf17d8b6981e",
  },
  {
    suite: "mbt packages/core/src/verifier/choice-spec.mbt.test.ts",
    from: 2,
    to: 4,
    digest:
      "sha256:db548c43fd05e9bb65b74c3c0f615c1d1991adca12149cf397ddd139311deda7",
  },
  {
    suite: "mbt packages/core/src/verifier/statement-closure.mbt.test.ts",
    from: 2,
    to: 4,
    digest:
      "sha256:33e92b1d27b3fd0027f69552fee4c403404ead0295e0a2e6c35fc8795bc77af7",
  },
  {
    suite: "mbt packages/cli/src/verify-refusal-3.mbt.test.ts",
    from: 1,
    to: 2,
    digest:
      "sha256:ea55572f3c20ad547cc6c4ac8efc5b05e15b05d52cb58526f66e3add4f197206",
  },
  {
    suite: "mbt packages/core/src/verifier/meta-compare.mbt.test.ts",
    from: 2,
    to: 3,
    digest:
      "sha256:ccc5caf513d9439b9e9747a7466e07c78ab5e84a806c27bbaeb03699036818f4",
  },
  {
    suite: "mbt packages/core/src/verifier/meta-provenance.mbt.test.ts",
    from: 1,
    to: 2,
    digest:
      "sha256:9b1854a796ff604b28612f6a0c6f2b53e1af3df36d2684caeef58ca240b2d878",
  },
  {
    suite: "mbt packages/core/src/witness/zero-magic-constant.mbt.test.ts",
    from: 79,
    to: 157,
    digest:
      "sha256:80a1da3728455e8173841f9cae329f60c6ef3f85c2e5c328d10d90ad6e269324",
  },
  {
    suite: "mbt packages/ops/src/specs-anchors.mbt.test.ts",
    from: 22,
    to: 43,
    digest:
      "sha256:efc7397d34af0a43a23be52fa1b8e406164d1ca58bd7250ce9a3950fdc372566",
  },
  {
    suite:
      "mbt packages/core/src/contract/reconciliation-convergence-seam.mbt.test.ts",
    from: 33,
    to: 65,
    digest:
      "sha256:eefd2e768cef6b037e1a99c933c267067ccaa4b79feecdae55bcdf283d2d35f5",
  },
  {
    suite: "mbt packages/cli/src/base-statements.mbt.test.ts",
    from: 1,
    to: 2,
    digest:
      "sha256:5d06f8433fbc125c8d947fecc650c2247942f7f1b50f0a277ef7741f84177d16",
  },
  {
    suite: "mbt packages/core/src/verifier/olean-boundary.mbt.test.ts",
    from: 2,
    to: 4,
    digest:
      "sha256:740582d4e66844c1a11724b5a0951a536d8e80f7b1a3693c46632c534f9cb7e6",
  },
  {
    suite: "mbt packages/core/src/witness/zero-magic-constant.mbt.test.ts",
    from: 40,
    to: 79,
    digest:
      "sha256:f010625d1a1febd0ac078518996f63a90754fe732a6c197203927c23f721a6c3",
  },
  {
    suite:
      "mbt packages/core/src/verifier/kcheck-conformance-2-mutants.mbt.test.ts",
    from: 3,
    to: 5,
    digest:
      "sha256:871caa866d72eb45265686126c6658fa8e38bfb16ece86534180c7f91e667c93",
  },
  {
    suite: "mbt packages/core/src/verifier/choice-spec-2.mbt.test.ts",
    from: 1,
    to: 3,
    digest:
      "sha256:451747199c20540ee9e3622ff2fe1c585bf759f3a2a82f1fe133f4ff526b9583",
  },
  {
    suite: "mbt packages/core/src/witness/obligation-tautology-2.mbt.test.ts",
    from: 40,
    to: 79,
    digest:
      "sha256:684623209feba567fc34f58e9ad1c2344b6bfce5eff53c898edd2ebc00a5a0c8",
  },
  {
    suite:
      "mbt packages/core/src/verifier/kcheck-conformance-mutants.mbt.test.ts",
    from: 3,
    to: 5,
    digest:
      "sha256:30d32e937e960d770ad5d2a9dec2c3ba8917684a2089f94b833011db4d8895ac",
  },
  {
    suite:
      "mbt packages/core/src/verifier/kcheck-conformance-2-mutants.mbt.test.ts",
    from: 2,
    to: 3,
    digest:
      "sha256:4ffbf28af9b2bd67c9553487358bc35b2011575fb207233d16fb1a9a2e24c335",
  },
  {
    suite: "mbt packages/core/src/verifier/decidable-audit.mbt.test.ts",
    from: 2,
    to: 3,
    digest:
      "sha256:08cd470353a0583ca31cb878c50e8d74ce870e30bd6a2846902c53901406b628",
  },
  {
    suite: "mbt packages/core/src/verifier/kcheck-session-mutants.mbt.test.ts",
    from: 8,
    to: 16,
    digest:
      "sha256:3d792dcfa435394f518aa4753d25a1418ade90cd58a69df0971788efe6de8bfb",
  },
  {
    suite: "mbt packages/core/src/contract/shell-scan.mbt.test.ts",
    from: 43,
    to: 85,
    digest:
      "sha256:ee6f89de916d53cba55edb27f508e4797fe45c468c6240cacbb9d3f55e45041b",
  },
  {
    suite: "mbt packages/core/src/verifier/statement-closure-2.mbt.test.ts",
    from: 1,
    to: 2,
    digest:
      "sha256:cea0f9a229f306f04f1d56784e4f3bc191c225079adc01fdc1458ecc6b8d042d",
  },
  {
    suite:
      "mbt packages/core/src/contract/adversarial-seam-harness.mbt.test.ts",
    from: 42,
    to: 84,
    digest:
      "sha256:644525eab792370256104ad76e30ca23b84c7256879f08be7e51ba7566f0b969",
  },
  {
    suite: "mbt packages/core/src/verifier/axiom-closure-2.mbt.test.ts",
    from: 2,
    to: 3,
    digest:
      "sha256:e780005f592a00b4b88f1f08deb4fa7a93ddb49dfb3081f0d644cd56073c13e3",
  },
  {
    suite: "mbt packages/core/src/verifier/anti-theater-mint-2.mbt.test.ts",
    from: 1,
    to: 2,
    digest:
      "sha256:f10a28b45527baa2d41387e98ebf4524174e2b6eff9639783d4c34d07a7f0d67",
  },
  {
    suite: "mbt packages/core/src/verifier/decidable-audit.mbt.test.ts",
    from: 1,
    to: 2,
    digest:
      "sha256:1f36dea064249d5eb916653cc881f68cb4b591aaa95b9289915506f9a23a0640",
  },
  {
    suite: "mbt packages/core/src/verifier/meta-compare.mbt.test.ts",
    from: 1,
    to: 2,
    digest:
      "sha256:2321a9aff82d9a4853a5095267be5ac39b1c8bc3ce8436cd92c3f4b2c1d43812",
  },
  {
    suite: "mbt packages/core/src/verifier/module-graph.mbt.test.ts",
    from: 2,
    to: 3,
    digest:
      "sha256:10fe2ea6f50da5b3d7d5b44cd0b3cdfe50edab1f65e1801bc91e08fa18a2777d",
  },
  {
    suite: "mbt packages/core/src/verifier/kcheck-arena-mutants.mbt.test.ts",
    from: 5,
    to: 10,
    digest:
      "sha256:5dee902dfee000d5ba6320c931516fc9c6cfbe4a41984ce7279105f21b81747c",
  },
  {
    suite:
      "mbt packages/core/src/verifier/kcheck-conformance-mutants.mbt.test.ts",
    from: 2,
    to: 3,
    digest:
      "sha256:a9546266b8f25928f323bfc7c49a37bb715be2cc013f953cdf36f93e274b99e4",
  },
  {
    suite: "mbt packages/ops/src/dogfood-statements.mbt.test.ts",
    from: 0,
    to: 31,
    digest:
      "sha256:51f011923feccd3b17201f2b96bf052c2357ce4c0aacac57098a5573190188c1",
  },
  {
    suite: "mbt packages/ops/src/dogfood-statements-2.mbt.test.ts",
    from: 0,
    to: 1,
    digest:
      "sha256:6a863a2283bd46a377b0cd6f8a4ebd876ccde7bbf50aa208c1b86bc76cae61c8",
  },
  {
    suite: "mbt packages/core/src/contract/seam-manifest-ratchet.mbt.test.ts",
    from: 0,
    to: 208,
    digest:
      "sha256:a2728cc070a2a9672558036b88882b05f7c09d108e4df33aa0bcd3f9bb8a8f41",
  },
  {
    suite: "mbt packages/cli/src/seam-manifest-gate.mbt.test.ts",
    from: 0,
    to: 10,
    digest:
      "sha256:2ffeab89f6bc315126e288079df2527ec98c912f390a1c9658d8c44ee5d8621f",
  },
  {
    suite: "mbt packages/cli/src/planted-fault-gate.mbt.test.ts",
    from: 6,
    to: 10,
    digest:
      "sha256:c2b379cdbd8b5a7bcffb5959c39fe625e3e89f895248698912fea2667ad6e875",
  },
  {
    suite: "mbt packages/cli/src/check-declared-checks.mbt.test.ts",
    from: 1,
    to: 2,
    digest:
      "sha256:706a076cbc214cec9ec01440969a33ad21dfd03543a3837a4504debbc5e07a49",
  },
  {
    suite: "mbt packages/cli/src/strict-zero.mbt.test.ts",
    from: 16,
    to: 17,
    digest:
      "sha256:58857c37ef5b2c7064ac3aa25fdbe0f353be32c0daa8d52c59070efe844b02d3",
  },
  {
    suite:
      "mbt packages/core/src/contract/adversarial-seam-harness.mbt.test.ts",
    from: 27,
    to: 30,
    digest:
      "sha256:c552f12dc1050ec3ceb4c9b4a214db8a410889b2b812309a1bf479606b6cc4c0",
  },
  {
    suite: "mbt packages/core/src/contract/targeted-mutation.mbt.test.ts",
    from: 1,
    to: 2,
    digest:
      "sha256:ac5bab1dc4dd9941a3c1dacae2ee73cefb9df62ad77cdda3e45ac7e7c26a37af",
  },
  {
    suite: "mbt packages/core/src/witness/obligation-tautology.mbt.test.ts",
    ranges: [
      { from: 4, to: 6 },
      { from: 7, to: 8 },
      { from: 12, to: 13 },
      { from: 14, to: 15 },
      { from: 16, to: 22 },
      { from: 23, to: 28 },
      { from: 29, to: 30 },
      { from: 31, to: 38 },
      { from: 39, to: 40 },
    ],
    digest:
      "sha256:8541a78cb63bf9317b2b60c1c4261b11f87e78dc4baf618142290dc37bc68b5a",
  },
  {
    suite: "mbt packages/core/src/witness/obligation-tautology-7.mbt.test.ts",
    ranges: [
      { from: 1, to: 2 },
      { from: 4, to: 9 },
      { from: 11, to: 12 },
      { from: 13, to: 14 },
      { from: 15, to: 21 },
      { from: 22, to: 39 },
    ],
    digest:
      "sha256:93f5c62a218d3d9620d88b00c0c581db8996f55ef308a5b1b1af87d9cd2668cc",
  },
  {
    suite: "mbt packages/core/src/witness/obligation-tautology-2.mbt.test.ts",
    ranges: [
      { from: 4, to: 6 },
      { from: 7, to: 9 },
      { from: 11, to: 13 },
      { from: 15, to: 18 },
      { from: 19, to: 30 },
      { from: 31, to: 37 },
      { from: 38, to: 40 },
    ],
    digest:
      "sha256:2b98a81267b073339195293c99898eb7e9ff1b16535650ca2de5411f9ada2e72",
  },
  {
    suite: "mbt packages/core/src/witness/obligation-tautology-3.mbt.test.ts",
    ranges: [
      { from: 1, to: 2 },
      { from: 5, to: 6 },
      { from: 7, to: 8 },
      { from: 10, to: 12 },
      { from: 15, to: 16 },
      { from: 17, to: 28 },
      { from: 30, to: 37 },
      { from: 38, to: 40 },
    ],
    digest:
      "sha256:af8fa3854b7bc7a5638dc7e69cec9f291b092c8cd6292c30c1ac3b6f90b3c875",
  },
  {
    suite: "mbt packages/core/src/witness/obligation-tautology-5.mbt.test.ts",
    ranges: [
      { from: 2, to: 3 },
      { from: 5, to: 6 },
      { from: 7, to: 8 },
      { from: 11, to: 13 },
      { from: 14, to: 20 },
    ],
    digest:
      "sha256:9c588a352be79955a23006886970d4fc21a506de0208f2912f1f215d5a07e278",
  },
  {
    suite: "mbt packages/core/src/witness/obligation-tautology-8.mbt.test.ts",
    ranges: [
      { from: 0, to: 6 },
      { from: 7, to: 19 },
    ],
    digest:
      "sha256:75500bedd99e8f7a7c63766aa3c372cb48e38b750c7bb9a36fd0748e06a692b0",
  },
  {
    suite: "mbt packages/core/src/witness/obligation-tautology-4.mbt.test.ts",
    ranges: [
      { from: 3, to: 5 },
      { from: 11, to: 14 },
      { from: 15, to: 27 },
      { from: 28, to: 29 },
      { from: 30, to: 39 },
    ],
    digest:
      "sha256:c918d043f32e6e2e82956e3e07b9de91645faaa4243d9021da0f6ab765e191aa",
  },
  {
    suite: "mbt packages/core/src/witness/obligation-tautology-6.mbt.test.ts",
    ranges: [
      { from: 0, to: 1 },
      { from: 3, to: 6 },
      { from: 7, to: 8 },
      { from: 12, to: 13 },
      { from: 14, to: 18 },
      { from: 19, to: 20 },
    ],
    digest:
      "sha256:8b1804fb8237c42db95174b8045bf8d4316e4878272cd386ee7db6b98de75221",
  },
  {
    suite: "mbt packages/core/src/witness/obligation-tautology-9.mbt.test.ts",
    ranges: [
      { from: 0, to: 6 },
      { from: 7, to: 19 },
    ],
    digest:
      "sha256:57091f5277de3c5325d2c6554ae3171481ed20246418ce290f5b3f9475f0d70d",
  },
  {
    suite: "mbt packages/core/src/witness/obligation-tautology-10.mbt.test.ts",
    ranges: [
      { from: 0, to: 4 },
      { from: 5, to: 9 },
      { from: 11, to: 13 },
      { from: 14, to: 39 },
    ],
    digest:
      "sha256:b948930f17a448d5919a6eca18fe32c1a27048659ee20baa0785f84be55dd74d",
  },
];

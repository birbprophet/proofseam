import * as Arr from "effect/Array";
import * as Order from "effect/Order";

export const CRATE = "proofseam_kcheck_core";
export const CRATE_DIR = "rust/proofseam-kcheck-core";
export const STEP_TIMEOUT_MS = 90_000;

export const PURE_MODULES = ["level", "policy", "nat"] as const;
export const PURE_SUBMODULES = new Map<string, ReadonlyArray<string>>([
  ["level", ["leq", "max_only"]],
]);
export const SUPPORT_MODULES = ["limits", "table"] as const;
export const MODULES: ReadonlyArray<string> = [
  ...PURE_MODULES,
  ...SUPPORT_MODULES,
];
export const PURE_FILES: ReadonlyArray<string> = Arr.flatMap(
  PURE_MODULES,
  (module) => [
    module,
    ...Arr.map(PURE_SUBMODULES.get(module) ?? [], (sub) => `${module}/${sub}`),
  ]
);
export const SOURCE_ENTRIES: ReadonlyArray<{
  readonly module: string;
  readonly file: string;
  readonly parent: string;
  readonly declName: string;
}> = [
  ...Arr.map(MODULES, (module) => ({
    module,
    file: module,
    parent: "lib",
    declName: module,
  })),
  ...Arr.flatMap(MODULES, (module) =>
    Arr.map(PURE_SUBMODULES.get(module) ?? [], (sub) => ({
      module,
      file: `${module}/${sub}`,
      parent: module,
      declName: sub,
    }))
  ),
];

export interface RealizeContract {
  readonly translated: ReadonlyArray<string>;
  readonly extractedOnly: ReadonlyArray<string>;
  readonly leanNames: Readonly<Record<string, string>>;
  readonly auxiliary: ReadonlyArray<string>;
  readonly externalAxioms: ReadonlyArray<string>;
}

export const KCHECK_REALIZE_CONTRACT: RealizeContract = {
  translated: [
    "level::LevelArena::all_params_declared",
    "level::LevelArena::burn",
    "level::LevelArena::covers",
    "level::LevelArena::exhausted",
    "level::LevelArena::get",
    "level::LevelArena::get_meta",
    "level::LevelArena::is_always_zero",
    "level::LevelArena::is_empty",
    "level::LevelArena::is_nonzero",
    "level::LevelArena::len",
    "level::LevelArena::node_meta",
    "level::LevelArena::refuel",
    "level::LevelArena::struct_eq",
    "level::LevelArena::zero",
    "level::NameTable::is_empty",
    "level::NameTable::len",
    "level::hash_level",
    "nat::Nat::as_limbs",
    "nat::Nat::bit_len",
    "nat::Nat::from_u64",
    "nat::Nat::is_zero",
    "nat::Nat::to_u64",
    "nat::NatOp::cost",
    "nat::NatOp::named",
    "nat::decimal_parse_cost",
    "nat::division_cost",
    "nat::quotient_limbs",
    "nat::split_u128",
    "policy::AxiomPolicy::standard",
    "policy::AxiomPolicy::strict",
  ],
  extractedOnly: [
    "level::<LevelArena as Default>::default",
    "level::<NameTable as Default>::default",
    "level::LeqBound::combine",
    "level::LeqBound::fail_below",
    "level::LeqMemo::push_positive",
    "level::LeqMemo::record_leq",
    "level::LeqMemo::record_uncond",
    "level::LeqMemo::record_witness",
    "level::LevelArena::build_leq_memo",
    "level::LevelArena::check_max_only_lhs",
    "level::LevelArena::check_max_only_lhs_map",
    "level::LevelArena::classify_leaf_params",
    "level::LevelArena::collect_leaf_max_depths",
    "level::LevelArena::collect_max_only_rhs",
    "level::LevelArena::covers_fast",
    "level::LevelArena::covers_max_offset_dep",
    "level::LevelArena::covers_param_bound",
    "level::LevelArena::eval_leq_max_offset",
    "level::LevelArena::finish_max_only_rhs_map",
    "level::LevelArena::imax",
    "level::LevelArena::intern_node",
    "level::LevelArena::is_equiv",
    "level::LevelArena::is_zero_equiv",
    "level::LevelArena::leq",
    "level::LevelArena::leq_max_offset",
    "level::LevelArena::leq_max_only",
    "level::LevelArena::leq_max_only_shared",
    "level::LevelArena::leq_normalized",
    "level::LevelArena::leq_offset",
    "level::LevelArena::leq_offset_fast",
    "level::LevelArena::lhs_has_succ",
    "level::LevelArena::lhs_is_well_formed",
    "level::LevelArena::max",
    "level::LevelArena::mk_imax",
    "level::LevelArena::mk_imax_normalized",
    "level::LevelArena::mk_imax_normalized_memo",
    "level::LevelArena::mk_max",
    "level::LevelArena::mk_max_normalized",
    "level::LevelArena::mk_max_normalized_memo",
    "level::LevelArena::new",
    "level::LevelArena::normalize",
    "level::LevelArena::normalize_node",
    "level::LevelArena::param",
    "level::LevelArena::rollback",
    "level::LevelArena::spend",
    "level::LevelArena::spill_max_only_lhs",
    "level::LevelArena::spill_max_only_rhs",
    "level::LevelArena::subst_params",
    "level::LevelArena::succ",
    "level::LevelArena::walk_max_cover",
    "level::LevelArena::walk_max_only",
    "level::LevelArena::with_limits",
    "level::NameTable::find_vacant_slot",
    "level::NameTable::get",
    "level::NameTable::grow_slots",
    "level::NameTable::intern",
    "level::NameTable::intern_name",
    "level::NameTable::lookup",
    "level::NameTable::matches_bytes",
    "level::NameTable::new",
    "level::NameTable::with_max_bytes",
    "level::PosDep::is_subset_of",
    "level::PosDep::min_depth",
    "level::PosDep::union",
    "level::PosDep::without",
    "level::fold_mix",
    "level::hash_name",
    "level::name_home",
    "level::name_id_of",
    "level::pick_better_cover",
    "level::pop_max_pending",
    "level::push_max_pending",
    "level::upsert_param_sup",
    "nat::<Nat as Default>::default",
    "nat::<Nat as From<u64>>::from",
    "nat::<Nat as Ord>::cmp",
    "nat::<Nat as PartialOrd>::partial_cmp",
    "nat::<Nat as fmt::Display>::fmt",
    "nat::<NatError as fmt::Display>::fmt",
    "nat::Nat::add",
    "nat::Nat::div_rem",
    "nat::Nat::div_rem_u64",
    "nat::Nat::exact_log2",
    "nat::Nat::from_limbs",
    "nat::Nat::mul",
    "nat::Nat::parse_decimal",
    "nat::Nat::parse_decimal_canonical",
    "nat::Nat::pred",
    "nat::Nat::shl",
    "nat::Nat::shl1_with_bit",
    "nat::Nat::shr",
    "nat::Nat::sub",
    "nat::Nat::succ",
    "nat::parse_validated_digits",
    "nat::trim_leading_zeros",
    "policy::<PolicyError as fmt::Display>::fmt",
    "policy::AxiomPolicy::allows_subset_of",
    "policy::AxiomPolicy::check_axiom",
    "policy::AxiomPolicy::custom",
    "policy::AxiomPolicy::is_allowed",
    "policy::AxiomPolicy::with_allowed",
  ],
  leanNames: {
    "level::LevelArena::exhausted": "level.LevelArena.impl.exhausted",
  },
  auxiliary: [
    "alloc.alloc.Global.Insts.CoreAllocAllocatorClone",
    "core.alloc.AllocatorClone",
    "level.Level",
    "level.Level.Insts.CoreCloneClone",
    "level.Level.Insts.CoreCloneClone.clone",
    "level.Level.Insts.CoreMarkerCopy",
    "level.LevelArena",
    "level.LevelArena.all_params_declared_loop",
    "level.LevelArena.all_params_declared_loop.body",
    "level.LevelArena.covers.closure",
    "level.LevelArena.covers.closure.Insts.CoreOpsFunctionFnOnceTupleBool",
    "level.LevelArena.covers.closure.Insts.CoreOpsFunctionFnOnceTupleBool.call_once",
    "level.LevelArena.covers.closure_1",
    "level.LevelArena.covers.closure_1.Insts.CoreOpsFunctionFnOnceTupleNameIdBool",
    "level.LevelArena.covers.closure_1.Insts.CoreOpsFunctionFnOnceTupleNameIdBool.call_once",
    "level.LevelArena.is_always_zero.closure",
    "level.LevelArena.is_always_zero.closure.Insts.CoreOpsFunctionFnOnceTupleLevelMetaBool",
    "level.LevelArena.is_always_zero.closure.Insts.CoreOpsFunctionFnOnceTupleLevelMetaBool.call_once",
    "level.LevelArena.is_nonzero.closure",
    "level.LevelArena.is_nonzero.closure.Insts.CoreOpsFunctionFnOnceTupleLevelMetaBool",
    "level.LevelArena.is_nonzero.closure.Insts.CoreOpsFunctionFnOnceTupleLevelMetaBool.call_once",
    "level.LevelId",
    "level.LevelId.Insts.CoreCmpEq",
    "level.LevelId.Insts.CoreCmpEq.assert_fields_are_eq",
    "level.LevelId.Insts.CoreCmpOrd",
    "level.LevelId.Insts.CoreCmpOrd.cmp",
    "level.LevelId.Insts.CoreCmpPartialEqLevelId",
    "level.LevelId.Insts.CoreCmpPartialEqLevelId.eq",
    "level.LevelId.Insts.CoreCmpPartialOrdLevelId",
    "level.LevelId.Insts.CoreCmpPartialOrdLevelId.partial_cmp",
    "level.LevelMeta",
    "level.LevelMeta.Insts.CoreCloneClone",
    "level.LevelMeta.Insts.CoreCloneClone.clone",
    "level.LevelMeta.Insts.CoreMarkerCopy",
    "level.NameId",
    "level.NameId.Insts.CoreCmpPartialEqNameId",
    "level.NameId.Insts.CoreCmpPartialEqNameId.eq",
    "level.NameTable",
    "nat.DECIMAL_CHUNK_DIGITS",
    "nat.Nat",
    "nat.NatOp",
    "nat.Repr",
    "policy.AxiomPolicy",
    "table.InternTable",
    "table.SETTLE",
    "table.SPREAD",
    "table.hash_words",
    "table.pair_key",
    "table.settle",
  ],
  externalAxioms: [
    "Str.Insts.CoreCmpPartialEqStr.eq",
    "U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from",
    "Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from",
    "alloc.collections.btree.set.BTreeSet",
    "alloc.collections.btree.set.BTreeSet.insert",
    "alloc.collections.btree.set.BTreeSetTGlobal.new",
    "alloc.vec.Vec.as_slice",
    "alloc.vec.Vec.pop",
    "core.mem.maybe_uninit.MaybeUninit",
    "core.num.U64.div_euclid",
    "core.num.U64.saturating_mul",
    "core.num.Usize.saturating_mul",
    "core.option.Option.Insts.CoreCmpPartialEqOption.eq",
    "core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual",
    "core.option.Option.Insts.CoreOpsTry_traitTry.branch",
    "core.option.Option.map_or_else",
    "core.option.OptionShared0T.copied",
    "core.result.Result.ok",
    "core.slice.Slice.last",
    "core.slice.raw.from_ref",
  ],
};

export interface RealizeCheck {
  readonly name: string;
  readonly ok: boolean;
  readonly detail: string;
}

export interface RealizeReport {
  readonly ok: boolean;
  readonly checks: ReadonlyArray<RealizeCheck>;
}

export interface RealizeEvidence {
  readonly charonCode: number;
  readonly aeneasCode: number;
  readonly leanCode: number;
  readonly llbc: string;
  readonly lean: string;
  readonly sources: ReadonlyMap<string, string>;
}

export const sorted = (xs: Iterable<string>): ReadonlyArray<string> =>
  Arr.sort(Arr.dedupe(Arr.fromIterable(xs)), Order.String);

export const repeated = (xs: ReadonlyArray<string>): ReadonlyArray<string> =>
  sorted(Arr.filter(xs, (x, index) => xs.indexOf(x) !== index));

export const memoLast = <K extends ReadonlyArray<unknown>, V>(
  compute: (...key: K) => V
): ((...key: K) => V) => {
  let last: { readonly key: K; readonly value: V } | undefined;
  return (...key) => {
    const known = last;
    if (
      known !== undefined &&
      Arr.every(key, (part, i) => part === known.key[i])
    )
      return known.value;
    const value = compute(...key);
    last = { key, value };
    return value;
  };
};

export const realizeUtilOps = {
  without: (
    xs: ReadonlyArray<string>,
    ys: ReadonlyArray<string>
  ): ReadonlyArray<string> => {
    const drop = new Set(ys);
    return sorted(Arr.filter(xs, (x) => !drop.has(x)));
  },
};

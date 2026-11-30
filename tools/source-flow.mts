/** The execution graphs Lean lowers a fragment's functions to (`verifier --lower-control-flow`). */
import { hasExactly, isJsonList, isJsonObject, nat, type Json, type JsonObject, type JsonRead, type JsonValue } from "./calculus.mts";
import type { Span } from "./span.mts";
import { requireWellFormed } from "./wire-strings.mts";

interface FlowBinding {
  name: string;
  source: Span;
}
interface EarlyBinding {
  statement: Span;
  name: string;
  initializer: Span;
  mutable: boolean;
}
interface FlowHandler {
  target: number;
  scope: FlowBinding[];
  binding: FlowBinding;
}
type FlowAction =
  | { kind: "end" }
  | { kind: "jump"; target: number }
  | { kind: "stmt"; statement: Span; next: number }
  | {
      kind: "declaration";
      statement: Span;
      name: string;
      initializer: Span;
      mutable: boolean;
      early: boolean;
      next: number;
    }
  /* The entry of a statement list declaring early bindings: their cells,
     holding the uninitialized marker, from here on. */
  | { kind: "early"; bindings: EarlyBinding[]; next: number }
  | { kind: "branch"; statement: Span; yes: number; no: number }
  | { kind: "return"; statement: Span }
  | { kind: "returnSave"; statement: Span; binding: FlowBinding; next: number }
  | { kind: "returnHeld"; binding: FlowBinding }
  | { kind: "rethrow"; binding: FlowBinding }
  | { kind: "discardThrow"; binding: FlowBinding; next: number }
  | {
      kind: "iteratorStart";
      statement: Span;
      binding: FlowBinding;
      next: number;
    }
  | {
      kind: "iteratorStep";
      statement: Span;
      binding: FlowBinding;
      element: FlowBinding;
      yes: number;
      no: number;
    };
interface SavedValue {
  id: number;
  name: string;
  source: Span;
  role: string;
}
type ExecutionEffect =
  | { kind: "none" | "havoc" }
  | { kind: "cellWrite"; name: string; value: Span }
  | { kind: "cellUpdate"; name: string; source: Span };
type ExecutionReference =
  | { kind: "local"; name: string; source: Span }
  | {
      kind: "field";
      source: Span;
      receiver: SavedValue;
      key: SavedValue | null;
    };
type ExecutionResult =
  | { kind: "unknown" }
  | { kind: "boolean"; value: boolean }
  | { kind: "saved" | "negated"; name: string };
export type ExecutionOperation =
  | {
      kind: "evaluate";
      source: Span;
      effect: ExecutionEffect;
      result: ExecutionResult;
    }
  | {
      kind: "methodRead";
      source: Span;
      receiver: SavedValue;
      key: SavedValue | null;
      call: Span;
    }
  | {
      kind: "invokeSaved";
      source: Span;
      receiver: SavedValue;
      method: SavedValue;
    }
  | { kind: "snapshotSpread"; source: Span; value: SavedValue; call: Span }
  | { kind: "snapshotObject"; source: Span; value: SavedValue }
  | { kind: "referenceRead"; source: Span; reference: ExecutionReference }
  | {
      kind: "referenceWrite";
      source: Span;
      reference: ExecutionReference;
      value: SavedValue;
    }
  | {
      kind: "updateSaved";
      source: Span;
      reference: ExecutionReference;
      previous: SavedValue;
      rhs: SavedValue | null;
    }
  | { kind: "positionRead"; source: Span; array: SavedValue; index: number }
  | {
      kind: "arrayRest";
      source: Span;
      array: SavedValue;
      start: number;
      slice: boolean;
    }
  | { kind: "emptyObject"; source: Span }
  | {
      kind: "addField";
      source: Span;
      base: SavedValue;
      key: string | { symbol: number };
      value: SavedValue;
      final: boolean;
    }
  | {
      kind: "mergeObjects";
      source: Span;
      left: SavedValue;
      right: SavedValue;
      final: boolean;
      assign: boolean;
    }
  | { kind: "outcome"; source: Span; truth: boolean };
export type ExecutionPlan =
  | { kind: "observe"; source: Span; evaluate: ExecutionPlan }
  | { kind: "atom"; source: Span; operation: ExecutionOperation }
  | {
      kind: "sequence";
      source: Span;
      binding: SavedValue;
      evaluate: ExecutionPlan;
      next: ExecutionPlan;
    }
  | {
      kind: "choose";
      source: Span;
      condition: Span;
      test: "truthy" | "nullish" | "defined";
      binding: SavedValue;
      evaluate: ExecutionPlan;
      yes: ExecutionPlan;
      no: ExecutionPlan;
    };
type BindingPlan =
  | { kind: "finish" }
  | {
      kind: "evaluate";
      value: SavedValue;
      plan: ExecutionPlan;
      next: BindingPlan;
    }
  | {
      kind: "defaultValue";
      value: SavedValue;
      result: SavedValue;
      fallback: ExecutionPlan;
      next: BindingPlan;
    }
  | {
      kind: "bind";
      name: string;
      origin: Span;
      value: SavedValue;
      next: BindingPlan;
    }
  | {
      kind: "input";
      name: string;
      index: number;
      value: SavedValue;
      next: BindingPlan;
    }
  | {
      kind: "readField";
      source: Span;
      receiver: SavedValue;
      field: string;
      value: SavedValue;
      next: BindingPlan;
    }
  | {
      kind: "readPosition";
      source: Span;
      array: SavedValue;
      index: number;
      value: SavedValue;
      next: BindingPlan;
    }
  | {
      kind: "objectRest";
      source: Span;
      receiver: SavedValue;
      drop: string[];
      value: SavedValue;
      next: BindingPlan;
    }
  | {
      kind: "arrayRest";
      source: Span;
      array: SavedValue;
      start: number;
      slice: boolean;
      value: SavedValue;
      next: BindingPlan;
    };
interface SourceExecution {
  source: Span;
  plan: ExecutionPlan;
}
interface FlowNode {
  id: number;
  point: string;
  source: Span;
  scope: FlowBinding[];
  handler: FlowHandler | null;
  action: FlowAction;
  executions: SourceExecution[];
  bindingPlan: BindingPlan | null;
}
/** `cells`: the body's mutable bindings held in cells, a `let` named with its
 * declaring statement, an assigned parameter with the owner; every other
 * mutable binding is a slot of the body's activation. */
interface FlowGraph {
  owner: Span;
  bodySpans: Span[];
  moduleReads: string[];
  entry: number;
  cells: FlowBinding[];
  prologue: BindingPlan | null;
  nodes: FlowNode[];
}
type FlowDocument = FlowGraph[];

function invalid(what: string): never {
  throw Error(`invalid control-flow document: ${what}`);
}
function object(value: JsonRead): JsonObject {
  if (!isJsonObject(value)) return invalid("object required");
  return value;
}
function exact(
  value: JsonObject,
  fields: readonly string[],
): void {
  if (!hasExactly(value, fields)) invalid("unexpected or missing fields");
}
function array(value: JsonRead): readonly JsonValue[] {
  if (!isJsonList(value)) return invalid("array required");
  return value;
}
function span(value: JsonRead): Span {
  const xs = array(value);
  if (xs.length !== 2) invalid("source span");
  const end = nat(xs[1]);
  const start = nat(xs[0]);
  if (end < start) invalid("source span");
  return [start, end];
}
function text(value: JsonRead): string {
  if (typeof value !== "string") return invalid("string required");
  return value;
}
function bindingOf(value: JsonRead): FlowBinding {
  const b = object(value);
  exact(b, ["name", "source"]);
  const name = b.name;
  if (typeof name !== "string") invalid("binding name");
  const source = span(b.source);
  return { name, source };
}
function scope(value: JsonRead): FlowBinding[] {
  const out: FlowBinding[] = [];
  for (const item of array(value)) out.push(bindingOf(item));
  return out;
}

function saved(value: JsonRead): SavedValue {
  const b = object(value);
  exact(b, ["id", "name", "source", "role"]);
  const id = nat(b.id);
  const source = span(b.source);
  const name = b.name;
  const role = b.role;
  if (typeof name !== "string" || typeof role !== "string")
    invalid("saved value");
  return { id, source, name, role };
}
function executionEffect(value: JsonRead): ExecutionEffect {
  const e = object(value);
  const kind = e.kind;
  switch (kind) {
    case "none": {
      exact(e, ["kind"]);
      return { kind: "none" };
    }
    case "havoc": {
      exact(e, ["kind"]);
      return { kind: "havoc" };
    }
    case "cellWrite": {
      exact(e, ["kind", "name", "value"]);
      const val = span(e.value);
      const name = e.name;
      if (typeof name !== "string") invalid("cell write name");
      return { kind: "cellWrite", name, value: val };
    }
    case "cellUpdate": {
      exact(e, ["kind", "name", "source"]);
      const source = span(e.source);
      const name = e.name;
      if (typeof name !== "string") invalid("cell update name");
      return { kind: "cellUpdate", name, source };
    }
    default:
      invalid("unknown execution effect");
  }
}
function referenceOf(value: JsonRead): ExecutionReference {
  const ref = object(value);
  const source = span(ref.source);
  const kind = ref.kind;
  switch (kind) {
    case "local": {
      exact(ref, ["kind", "name", "source"]);
      const name = ref.name;
      if (typeof name !== "string") invalid("local reference name");
      return { kind: "local", name, source };
    }
    case "field": {
      exact(ref, ["kind", "source", "receiver", "key"]);
      const receiver = saved(ref.receiver);
      const rawKey = ref.key;
      const key = rawKey === null ? null : saved(rawKey);
      return { kind: "field", source, receiver, key };
    }
    default:
      invalid("unknown execution reference");
  }
}
function executionResult(value: JsonRead): ExecutionResult {
  const r = object(value);
  const kind = r.kind;
  switch (kind) {
    case "unknown": {
      exact(r, ["kind"]);
      return { kind: "unknown" };
    }
    case "boolean": {
      exact(r, ["kind", "value"]);
      const val = r.value;
      if (typeof val !== "boolean") invalid("Boolean execution result");
      return { kind: "boolean", value: val };
    }
    case "saved": {
      exact(r, ["kind", "name"]);
      const name = r.name;
      if (typeof name !== "string") invalid("saved execution result");
      return { kind: "saved", name };
    }
    case "negated": {
      exact(r, ["kind", "name"]);
      const name = r.name;
      if (typeof name !== "string") invalid("saved execution result");
      return { kind: "negated", name };
    }
    default:
      invalid("unknown execution result");
  }
}
function operationOf(value: JsonRead): ExecutionOperation {
  const op = object(value);
  const source = span(op.source);
  const kind = op.kind;
  switch (kind) {
    case "evaluate": {
      exact(op, ["kind", "source", "effect", "result"]);
      const result = executionResult(op.result);
      const effect = executionEffect(op.effect);
      return { kind: "evaluate", source, effect, result };
    }
    case "methodRead": {
      exact(op, ["kind", "source", "receiver", "key", "call"]);
      const receiver = saved(op.receiver);
      const rawKey = op.key;
      const key = rawKey === null ? null : saved(rawKey);
      const call = span(op.call);
      return { kind: "methodRead", source, receiver, key, call };
    }
    case "invokeSaved": {
      exact(op, ["kind", "source", "receiver", "method"]);
      const receiver = saved(op.receiver);
      const method = saved(op.method);
      return { kind: "invokeSaved", source, receiver, method };
    }
    case "snapshotSpread": {
      exact(op, ["kind", "source", "value", "call"]);
      const val = saved(op.value);
      const call = span(op.call);
      return { kind: "snapshotSpread", source, value: val, call };
    }
    case "snapshotObject": {
      exact(op, ["kind", "source", "value"]);
      const val = saved(op.value);
      return { kind: "snapshotObject", source, value: val };
    }
    case "referenceRead": {
      exact(op, ["kind", "source", "reference"]);
      const reference = referenceOf(op.reference);
      return { kind: "referenceRead", source, reference };
    }
    case "referenceWrite": {
      exact(op, ["kind", "source", "reference", "value"]);
      const reference = referenceOf(op.reference);
      const val = saved(op.value);
      return { kind: "referenceWrite", source, reference, value: val };
    }
    case "updateSaved": {
      exact(op, ["kind", "source", "reference", "previous", "rhs"]);
      const reference = referenceOf(op.reference);
      const previous = saved(op.previous);
      const rawRhs = op.rhs;
      const rhs = rawRhs === null ? null : saved(rawRhs);
      return { kind: "updateSaved", source, reference, previous, rhs };
    }
    case "positionRead": {
      exact(op, ["kind", "source", "array", "index"]);
      const arr = saved(op.array);
      const index = nat(op.index);
      return { kind: "positionRead", source, array: arr, index };
    }
    case "arrayRest": {
      exact(op, ["kind", "source", "array", "start", "slice"]);
      const arr = saved(op.array);
      const start = nat(op.start);
      const slice = op.slice;
      if (typeof slice !== "boolean") invalid("array rest mode");
      return { kind: "arrayRest", source, array: arr, start, slice };
    }
    case "emptyObject": {
      exact(op, ["kind", "source"]);
      return { kind: "emptyObject", source };
    }
    case "addField": {
      exact(op, ["kind", "source", "base", "key", "value", "final"]);
      const base = saved(op.base);
      const val = saved(op.value);
      const isFinal = op.final;
      if (typeof isFinal !== "boolean") invalid("object completion");
      const rawKey = op.key;
      let key: string | { symbol: number };
      if (typeof rawKey !== "string") {
        const symbolKey = object(rawKey);
        exact(symbolKey, ["symbol"]);
        key = { symbol: nat(symbolKey.symbol) };
      } else key = rawKey;
      return { kind: "addField", source, base, key, value: val, final: isFinal };
    }
    case "mergeObjects": {
      exact(op, ["kind", "source", "left", "right", "final", "assign"]);
      const left = saved(op.left);
      const right = saved(op.right);
      const isFinal = op.final;
      const assign = op.assign;
      if (typeof isFinal !== "boolean" || typeof assign !== "boolean")
        invalid("object merge mode");
      return {
        kind: "mergeObjects",
        source,
        left,
        right,
        final: isFinal,
        assign,
      };
    }
    case "outcome": {
      exact(op, ["kind", "source", "truth"]);
      const truth = op.truth;
      if (typeof truth !== "boolean") invalid("condition outcome");
      return { kind: "outcome", source, truth };
    }
    default:
      invalid("unknown execution operation");
  }
}
function planOf(value: JsonRead): ExecutionPlan {
  const p = object(value);
  const source = span(p.source);
  const kind = p.kind;
  switch (kind) {
    case "observe": {
      exact(p, ["kind", "source", "evaluate"]);
      const evaluate = planOf(p.evaluate);
      return { kind: "observe", source, evaluate };
    }
    case "atom": {
      exact(p, ["kind", "source", "operation"]);
      const operation = operationOf(p.operation);
      return { kind: "atom", source, operation };
    }
    case "sequence": {
      exact(p, ["kind", "source", "binding", "evaluate", "next"]);
      const binding = saved(p.binding);
      const evaluate = planOf(p.evaluate);
      const next = planOf(p.next);
      return { kind: "sequence", source, binding, evaluate, next };
    }
    case "choose": {
      exact(p, [
        "kind",
        "source",
        "condition",
        "test",
        "binding",
        "evaluate",
        "yes",
        "no",
      ]);
      const condition = span(p.condition);
      const test = p.test;
      if (test !== "truthy" && test !== "nullish" && test !== "defined")
        invalid("branch test");
      const binding = saved(p.binding);
      const evaluate = planOf(p.evaluate);
      const yes = planOf(p.yes);
      const no = planOf(p.no);
      return {
        kind: "choose",
        source,
        condition,
        test,
        binding,
        evaluate,
        yes,
        no,
      };
    }
    default:
      invalid("unknown execution plan");
  }
}
function bindingPlan(value: JsonRead): BindingPlan {
  const b = object(value);
  const kind = b.kind;
  if (kind === "finish") {
    exact(b, ["kind"]);
    return { kind: "finish" };
  }
  const decodedValue = saved(b.value);
  switch (kind) {
    case "evaluate": {
      exact(b, ["kind", "value", "plan", "next"]);
      const plan = planOf(b.plan);
      const next = bindingPlan(b.next);
      return { kind: "evaluate", value: decodedValue, plan, next };
    }
    case "defaultValue": {
      exact(b, ["kind", "value", "result", "fallback", "next"]);
      const result = saved(b.result);
      const fallback = planOf(b.fallback);
      const next = bindingPlan(b.next);
      return { kind: "defaultValue", value: decodedValue, result, fallback, next };
    }
    case "bind": {
      exact(b, ["kind", "name", "origin", "value", "next"]);
      const name = text(b.name);
      const origin = span(b.origin);
      const next = bindingPlan(b.next);
      return { kind: "bind", name, origin, value: decodedValue, next };
    }
    case "input": {
      exact(b, ["kind", "name", "index", "value", "next"]);
      const name = text(b.name);
      const index = nat(b.index);
      const next = bindingPlan(b.next);
      return { kind: "input", name, index, value: decodedValue, next };
    }
    case "readField": {
      exact(b, ["kind", "source", "receiver", "field", "value", "next"]);
      const source = span(b.source);
      const receiver = saved(b.receiver);
      const field = text(b.field);
      const next = bindingPlan(b.next);
      return {
        kind: "readField",
        source,
        receiver,
        field,
        value: decodedValue,
        next,
      };
    }
    case "readPosition": {
      exact(b, ["kind", "source", "array", "index", "value", "next"]);
      const source = span(b.source);
      const arr = saved(b.array);
      const index = nat(b.index);
      const next = bindingPlan(b.next);
      return { kind: "readPosition", source, array: arr, index, value: decodedValue, next };
    }
    case "objectRest": {
      exact(b, ["kind", "source", "receiver", "drop", "value", "next"]);
      const source = span(b.source);
      const receiver = saved(b.receiver);
      const drop: string[] = [];
      for (const item of array(b.drop)) drop.push(text(item));
      const next = bindingPlan(b.next);
      return {
        kind: "objectRest",
        source,
        receiver,
        drop,
        value: decodedValue,
        next,
      };
    }
    case "arrayRest": {
      exact(b, ["kind", "source", "array", "start", "slice", "value", "next"]);
      const source = span(b.source);
      const arr = saved(b.array);
      const start = nat(b.start);
      const slice = b.slice;
      if (typeof slice !== "boolean") invalid("binding array rest mode");
      const next = bindingPlan(b.next);
      return {
        kind: "arrayRest",
        source,
        array: arr,
        start,
        slice,
        value: decodedValue,
        next,
      };
    }
    default:
      invalid("unknown binding plan");
  }
}

function flowAction(
  value: JsonRead,
  edge: (target: JsonRead) => number,
): FlowAction {
  const action = object(value);
  const kind = action.kind;
  switch (kind) {
    case "end": {
      exact(action, ["kind"]);
      return { kind: "end" };
    }
    case "jump": {
      exact(action, ["kind", "target"]);
      const target = edge(action.target);
      return { kind: "jump", target };
    }
    case "stmt": {
      exact(action, ["kind", "statement", "next"]);
      const statement = span(action.statement);
      const next = edge(action.next);
      return { kind: "stmt", statement, next };
    }
    case "declaration": {
      exact(action, [
        "kind",
        "statement",
        "name",
        "initializer",
        "mutable",
        "early",
        "next",
      ]);
      const statement = span(action.statement);
      const name = text(action.name);
      const initializer = span(action.initializer);
      const mutable = action.mutable;
      if (typeof mutable !== "boolean")
        invalid("declaration storage mode");
      const early = action.early;
      if (typeof early !== "boolean")
        invalid("declaration's early flag");
      const next = edge(action.next);
      return {
        kind: "declaration",
        statement,
        name,
        initializer,
        mutable,
        early,
        next,
      };
    }
    case "early": {
      exact(action, ["kind", "bindings", "next"]);
      const bindings: EarlyBinding[] = [];
      for (const b of array(action.bindings)) {
        const e = object(b);
        exact(e, ["statement", "name", "initializer", "mutable"]);
        const statement = span(e.statement);
        const name = text(e.name);
        const initializer = span(e.initializer);
        const mutable = e.mutable;
        if (typeof mutable !== "boolean")
          invalid("early binding's storage mode");
        bindings.push({ statement, name, initializer, mutable });
      }
      const next = edge(action.next);
      return { kind: "early", bindings, next };
    }
    case "branch": {
      exact(action, ["kind", "statement", "yes", "no"]);
      const statement = span(action.statement);
      const yes = edge(action.yes);
      const no = edge(action.no);
      return { kind: "branch", statement, yes, no };
    }
    case "return": {
      exact(action, ["kind", "statement"]);
      const statement = span(action.statement);
      return { kind: "return", statement };
    }
    case "returnSave": {
      exact(action, ["kind", "statement", "binding", "next"]);
      const statement = span(action.statement);
      const binding = bindingOf(action.binding);
      const next = edge(action.next);
      return { kind: "returnSave", statement, binding, next };
    }
    case "iteratorStart": {
      exact(action, ["kind", "statement", "binding", "next"]);
      const statement = span(action.statement);
      const binding = bindingOf(action.binding);
      const next = edge(action.next);
      return { kind: "iteratorStart", statement, binding, next };
    }
    case "returnHeld": {
      exact(action, ["kind", "binding"]);
      const binding = bindingOf(action.binding);
      return { kind: "returnHeld", binding };
    }
    case "rethrow": {
      exact(action, ["kind", "binding"]);
      const binding = bindingOf(action.binding);
      return { kind: "rethrow", binding };
    }
    case "discardThrow": {
      exact(action, ["kind", "binding", "next"]);
      const binding = bindingOf(action.binding);
      const next = edge(action.next);
      return { kind: "discardThrow", binding, next };
    }
    case "iteratorStep": {
      exact(action, ["kind", "statement", "binding", "element", "yes", "no"]);
      const statement = span(action.statement);
      const binding = bindingOf(action.binding);
      const element = bindingOf(action.element);
      const yes = edge(action.yes);
      const no = edge(action.no);
      return { kind: "iteratorStep", statement, binding, element, yes, no };
    }
    default:
      invalid("unknown action kind");
  }
}

export function decodeFlowDocument(value: Json): FlowDocument {
  requireWellFormed(value, "flow document");
  const owners = new Set<string>();
  const document: FlowDocument = [];
  for (const raw of array(value)) {
    const graph = object(raw);
    exact(graph, ["owner", "bodySpans", "entry", "cells", "prologue", "nodes", "moduleReads"]);
    const ownerSpan = span(graph.owner);
    const prologue =
      graph.prologue === null ? null : bindingPlan(graph.prologue);
    const bodySpans: Span[] = [];
    for (const rawSpan of array(graph.bodySpans)) bodySpans.push(span(rawSpan));
    const cells = scope(graph.cells);
    const owner = ownerSpan.join(":");
    if (owners.has(owner)) invalid("duplicate graph owner");
    owners.add(owner);
    const nodes = array(graph.nodes);
    const edge = (target: unknown): number => {
      const index = nat(target);
      if (index >= nodes.length) invalid("edge names a missing node");
      return index;
    };
    const entry = edge(graph.entry);
    const decodedNodes: FlowNode[] = [];
    for (let id = 0; id < nodes.length; id++) {
      const rawNode = nodes[id];
      const node = object(rawNode);
      exact(node, [
        "id",
        "point",
        "source",
        "scope",
        "handler",
        "action",
        "executions",
        "bindingPlan",
      ]);
      const point = `${owner}:${id}`;
      const nodeId = nat(node.id);
      if (nodeId !== id || node.point !== point) invalid("node identity");
      const source = span(node.source);
      const nodeScope = scope(node.scope);
      const decodedBindingPlan =
        node.bindingPlan === null ? null : bindingPlan(node.bindingPlan);
      const executions: SourceExecution[] = [];
      for (const rawExecution of array(node.executions)) {
        const execution = object(rawExecution);
        exact(execution, ["source", "plan"]);
        const source = span(execution.source);
        const decodedPlan = planOf(execution.plan);
        executions.push({ source, plan: decodedPlan });
      }
      let handler: FlowHandler | null = null;
      if (node.handler !== null) {
        const h = object(node.handler);
        exact(h, ["target", "scope", "binding"]);
        const target = edge(h.target);
        const handlerScope = scope(h.scope);
        const handlerBinding = bindingOf(h.binding);
        handler = { target, scope: handlerScope, binding: handlerBinding };
      }
      const action = flowAction(node.action, edge);
      decodedNodes.push({
        id: nodeId,
        point,
        source,
        scope: nodeScope,
        handler,
        action,
        executions,
        bindingPlan: decodedBindingPlan,
      });
    }
    const moduleReads: string[] = [];
    for (const rawRead of array(graph.moduleReads)) moduleReads.push(text(rawRead));
    document.push({
      owner: ownerSpan,
      prologue,
      bodySpans,
      moduleReads,
      cells,
      entry,
      nodes: decodedNodes,
    });
  }
  return document;
}

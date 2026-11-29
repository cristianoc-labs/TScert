// Contextually typed closures whose parameters have written or parser-filled
// types and whose return type is omitted inherit the contextual callable's
// expected return type when walking their bodies, so fresh object literals
// returned inside them keep literal tags and mutable union field contracts.

export type Tagged =
  | { k: "binder"; name: string; res: number | null }
  | { k: "other"; value: number };

export type Scope = {
  x: number;
  associated?: (name: string) => Tagged;
  named: (a: number) => Tagged;
};

export function spreadMethods(scope: Scope): Scope {
  const inner: Scope = {
    ...scope,
    associated(name) {
      if (name === "") return { k: "other", value: 0 };
      return { k: "binder", name, res: null };
    },
    named(a) {
      if (a > 0) return { k: "binder", name: "a", res: null };
      return scope.named(a);
    },
  };
  return inner;
}

export function plainLiteralMethod(scope: Scope): Scope {
  const inner: Scope = {
    x: scope.x,
    named(a) {
      if (a > 0) return { k: "binder", name: "a", res: null };
      return scope.named(a);
    },
  };
  return inner;
}

export function explicitParamArrow(): (a: number) => Tagged {
  const block: (a: number) => Tagged = (a: number) => {
    if (a > 0) return { k: "binder", name: "a", res: null };
    return { k: "other", value: a };
  };
  const expr: (a: number) => Tagged = (a: number) => ({
    k: "binder",
    name: "b",
    res: a,
  });
  return block(1).k === "binder" ? block : expr;
}

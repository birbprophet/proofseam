let pending: Promise<void> | undefined;

export const startParserRuntime = (start: () => Promise<void>): Promise<void> =>
  (pending ??= start().finally(() => {
    pending = undefined;
  }));

# Private author reader

From the root of a prepared private checkout, run the following command using Python 3.9 or later on macOS or Linux. It uses only the standard library.

```sh
python3 scripts/serve-private.py
```

Open [the reader](http://127.0.0.1:4187/) on the same machine. The bare root redirects to [U03.T01 with typed CNL beside Human Lean](http://127.0.0.1:4187/?local=1&formal=1&left=typed&right=lean#U03.T01). The terminal prints the full address. Leave that terminal open during review and press Ctrl+C there when finished.

- For the expanded version, [use expanded typed CNL](http://127.0.0.1:4187/?local=1&formal=1&left=expandedTyped&right=lean#U03.T01). The view names are case-sensitive.
- Keep `local=1&formal=1` in saved HTTP links. The first flag enables the private source index and the second loads the prepared formal editions. Change the fragment to select a document or atom.
- If the port is occupied, run `python3 scripts/serve-private.py --port 0` for a free port, or give a specific port with `--port 4188`. Use the printed numeric address.
- The server reads existing files. It does not generate editions, run Lean, start a browser, or stop other processes. If an index is missing, use the authorized checkout that contains the private data. A fresh public clone lacks those files.

## Without a server

Open `Local-reader.html` directly from the checkout in a browser using a file URL. Keep the adjacent assets, including the hidden `.local` directory, in place. The offline page uses `.local/records.js` and `.local/editions.js`. For the same initial comparison, append `?left=typed&right=lean#U03.T01` to its file URL. Offline bundles are snapshots. They can differ from newer HTTP data until the maintainer refreshes them.

## Access boundary

The HTTP launcher listens only on `127.0.0.1` and checks the Host header. It allows read-only requests for reader assets, linked public reference material, private source records, page images, illustrations, review notes, and the prepared JSON indexes. It serves no directory listings, raw checks, submissions, formal input directories, repository metadata, or offline JavaScript bundles. It rejects symlinks at every requested path component. A request to `/Local-reader.html` over HTTP redirects to the private HTTP entry point.

Loopback provides no per-user authentication. Other local processes and users on this machine may be able to read the served material while it is running. Use a trusted machine, keep private bundles out of public checkouts, and do not forward the port or expose it through a proxy.

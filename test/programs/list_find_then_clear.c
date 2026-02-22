typedef struct Entry Entry;

struct Entry {
    uint32_t key;
    uint8_t *_Nullable data;
    Entry *_Nullable next;
};

typedef struct Table {
    Entry *_Nullable head;
} Table;

bool table_add(Table *_Nonnull table, uint32_t key)
{
    Entry *entry = (Entry *)calloc(1, sizeof(Entry));
    if (entry == nullptr) {
        return false;
    }
    entry->key = key;
    entry->data = (uint8_t *)malloc(4);
    entry->next = table->head;
    table->head = entry;
    return true;
}

Entry *_Nullable table_find(const Table *_Nonnull table, uint32_t key)
{
    Entry *entry = table->head;
    while (entry != nullptr && entry->key != key) {
        entry = entry->next;
    }
    return entry;
}

static void table_clear(Table *_Nonnull table)
{
    while (table->head != nullptr) {
        Entry *entry = table->head;
        table->head = entry->next;
        free(entry);
    }
}

uint32_t table_first_then_clear(Table *_Nonnull table)
{
    const Entry *entry = table_find(table, 1);
    if (entry == nullptr) {
        return 0;
    }
    table_clear(table);
    return entry->key; // error: entry may point to freed memory where it's dereferenced
}
